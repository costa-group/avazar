import Corellzk2smt.Config
import Corellzk2smt.SymExec.Basic
import Corellzk2smt.FFConstraints.Basic
import Corellzk2smt.Language.Core.Syntax.AST

namespace Corellzk2smt.SymExec.BinaryExpansion

open Corellzk2smt.Config
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.Language.Core.Syntax.AST

/-- Encodes "`v`'s value is `0` or `1`," under whichever of the two schemes
    `gconf.sym_exec.boolFFVarScm` selects. For a literal `.val x`, there is nothing to encode as a
    formula -- instead `x` itself is checked directly, right here, and rejected with
    `Except.error` if it isn't actually `0` or `1` (a constant that isn't boolean can never be made
    boolean by any formula, so failing fast here is the only sound option). -/
def bool_ffterm {c : ZKConfig}
    (gconf : GlobalConfig c)
    (_sconf : SymExecConfig c)
  (v : FFTerm c) : Except String (FFFormula c) :=
  match v with
  | FFTerm.val x =>
    if x = 0 ∨ x = 1 then
      Except.ok FFFormula.true
    else
      Except.error "bool_ffterm: constant value is not 0 or 1"
  | _ =>
    match gconf.sym_exec.boolFFVarScm with
    | .range =>
      Except.ok (FFFormula.range v 0 1)
    | .mul =>
      Except.ok (FFFormula.eq (FFTerm.mul v (FFTerm.sub (FFTerm.val 1) v))
                   (FFTerm.val 0))


/- The formula of `bool_ffterm` for a variable, which never fails. -/
def bool_ffvar {c : ZKConfig} (gconf : GlobalConfig c) (v : FFVar) : FFFormula c :=
  match gconf.sym_exec.boolFFVarScm with
  | .range => FFFormula.range (FFTerm.var v) 0 1
  | .mul => FFFormula.eq (FFTerm.mul (FFTerm.var v) (FFTerm.sub (FFTerm.val 1) (FFTerm.var v)))
              (FFTerm.val 0)

/- The conjunction of two formulas, without those that are trivially true. -/
def mkAnd {c : ZKConfig} (f g : FFFormula c) : FFFormula c :=
  match f, g with
  | .true, _ => g
  | _, .true => f
  | _, _ => .and f g

/- The result of a binary expansion, and in general of any computation of a list of bits. -/
structure BinExpanSpec (c : ZKConfig) where
  -- The output symbolic environment. It is needed because we store the binary expansion of a
  -- variable, to be reused later.
  outSymEnv : SymEnv c := emptySymEnv
  -- the next available variable id after the binary expansion
  nextVarId : Nat := 0
  -- The formula that relates the bits to the original value, if needed (if it has been
  -- expanded already, or it is a constant, then there is no need)
  f : FFFormula c := FFFormula.true
  -- The bits, from the least significant to the most significant. There are at most c.k bits, the
  -- missing ones are 0.
  bits : Bits := []

/- Binary expansion of a constant. As an optimization, the number of bits is determined by the
   value of the constant, so we can have fewer bits than c.k.
-/
def binexpn_const {c : ZKConfig}
    (sconf : SymExecConfig c) (senv : SymEnv c) (v : FF c)
  : BinExpanSpec c :=
  let k := v.val.log2 + 1 -- k is at most c.k
  { outSymEnv := senv,
    nextVarId := sconf.nextVarId,
    f := FFFormula.true,
    bits := (List.range k).map (fun i => Bit.const (v.val.testBit i)) }

/- The sum of the constant bits, the first one has the weight 2^pow. -/
def const_bits_sum (pow : Nat) (bits : Bits) : Nat :=
  match bits with
  | [] => 0
  | .const true :: rest => 2 ^ pow + const_bits_sum (pow + 1) rest
  | _ :: rest => const_bits_sum (pow + 1) rest

/- The sum of two terms, without the first one if it is 0. -/
def mkAdd {c : ZKConfig} (t1 t2 : FFTerm c) : FFTerm c :=
  match t1 with
  | FFTerm.val n => if n = 0 then t2 else FFTerm.add t1 t2
  | _ => FFTerm.add t1 t2

/- Add the bits that are variables to the term `acc`, the first one has the weight 2^pow. -/
def add_var_bits {c : ZKConfig} (acc : FFTerm c) (pow : Nat) (bits : Bits) : FFTerm c :=
  match bits with
  | [] => acc
  | .const _ :: rest => add_var_bits acc (pow + 1) rest
  | .var v :: rest =>
    let bitTerm := if pow = 0 then FFTerm.var v
                   else FFTerm.mul (FFTerm.var v) (FFTerm.val (2 ^ pow))
    add_var_bits (mkAdd acc bitTerm) (pow + 1) rest

/- `v` is the sum of bits[i] * 2^i. The constant bits are added in advance. -/
def to_sum {c : ZKConfig} (bits : Bits) (v : FFTerm c) : FFFormula c :=
  FFFormula.eq v (add_var_bits (FFTerm.val (const_bits_sum 0 bits)) 0 bits)

/- The bits that are variables are 0 or 1. -/
def bit_constraints {c : ZKConfig} (gconf : GlobalConfig c) (bits : Bits) : FFFormula c :=
  match bits with
  | [] => FFFormula.true
  | .const _ :: rest => bit_constraints gconf rest
  | .var v :: rest => mkAnd (bool_ffvar gconf v) (bit_constraints gconf rest)

/- The sum of the bits is computed modulo p, so the bits of x+p also give x when x+p fits in
   c.k bits. To exclude them, we require that x is at least 2^(k-1) when the most significant
   bit is 1: then x+p >= 2^k does not fit. When it is 0, the number is smaller than 2^(k-1),
   which is smaller than p, so it can only be x. As signed values, 2^(k-1) and -1 (i.e., p-1)
   are both negative, so the range is well defined for every prime.
-/
def deterministic_constraints {c : ZKConfig} (var : FFVar) (msb : FFVar) : FFFormula c :=
  FFFormula.imply (FFFormula.eq (FFTerm.var msb) (FFTerm.val 1))
                  (FFFormula.range (FFTerm.var var) (2^(c.k-1)) (-1))

def binexpn_var {c : ZKConfig}
    (gconf : GlobalConfig c) (sconf : SymExecConfig c) (senv : SymEnv c)
    (id : VarID) (v : FFVarWithBinRep)
  : BinExpanSpec c :=
  match v.bits with
  | none =>
    let startId := sconf.nextVarId
    let bits := (List.range c.k).map (fun i => Bit.var (startId + i))
    let f := mkAnd (to_sum bits (FFTerm.var v.var))
               (mkAnd (bit_constraints gconf bits)
                 (deterministic_constraints v.var (startId + (c.k - 1))))
    { outSymEnv := setVar senv id
        (SymValue.simple (SimpleSymVal.ffvar { var := v.var, bits := some bits })),
      nextVarId := startId + c.k,
      f := f,
      bits := bits }
  | some bits =>
    { outSymEnv := senv,
      nextVarId := sconf.nextVarId,
      -- no need to relate the bits to the original variable, since it is already done
      f := FFFormula.true,
      bits := bits }

def binexpn {c : ZKConfig}
    (gconf : GlobalConfig c) (sconf : SymExecConfig c) (senv : SymEnv c) (s : SimpleExpr c)
  : Except String (BinExpanSpec c) :=
  match s with
  | .var id =>
    match getVar senv id with
    | Except.ok (SymValue.simple (SimpleSymVal.const v)) =>
        Except.ok (binexpn_const sconf senv v)
    | Except.ok (SymValue.simple (SimpleSymVal.ffvar v)) =>
        Except.ok (binexpn_var gconf sconf senv id v)
    | Except.ok (SymValue.array _) => Except.error s!"Variable '{id}' is an array"
    | Except.error err => Except.error err
  | .val v _ => Except.ok (binexpn_const sconf senv v)

end Corellzk2smt.SymExec.BinaryExpansion
