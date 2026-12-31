import Corellzk2smt.Basic
import Corellzk2smt.Config
import Corellzk2smt.SymExec.Basic
import Corellzk2smt.SymExec.Common
import Corellzk2smt.FFConstraints.Basic
import Corellzk2smt.Language.Core.Syntax.AST
import Corellzk2smt.Language.Core.Semantics.Basic
import Corellzk2smt.SymExec.BinaryExpansion

/-!
Symbolic execution of the bitwise operators (`& | ^ << >>` and unary bitwise negation `~`),
dispatched to from `seEvalExpr` (`SymExec/Assignment.lean`). The case where all operands are
constants is already handled by `seEvalAssignmentConst` (`Assignment.lean`). In the general case the
operands are expanded to bits (`SymExec/BinaryExpansion.lean`), and whatever can be evaluated is
evaluated: a bit of the result is a new variable only when it cannot be a constant or a bit of an
operand.
-/

namespace Corellzk2smt.SymExec.BigStep

open Corellzk2smt.Config (GlobalConfig)
open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Semantics.Basic
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.SymExec.BinaryExpansion

/- Compute a bit of the result from those of the operands. It returns the bit, the next available
   variable id, and a formula that defines the bit (if it is a new variable). -/
abbrev f_bin_calc_t (c : ZKConfig) :=
  GlobalConfig c → SymExecConfig c → Bit → Bit → Bit × Nat × FFFormula c

abbrev f_mono_calc_t (c : ZKConfig) :=
  GlobalConfig c → SymExecConfig c → Bit → Bit × Nat × FFFormula c

/- A new bit, whose value is that of `t` -/
def new_bit {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c) (t : FFTerm c)
  : Bit × Nat × FFFormula c :=
  let bitVar := sconf.nextVarId
  (Bit.var bitVar, sconf.nextVarId + 1,
    FFFormula.and (FFFormula.eq (FFTerm.var bitVar) t) (bool_ffvar gconf bitVar))

-- $r_i = 1 - a_i$
def calc_not {c : ZKConfig} : f_mono_calc_t c := fun gconf sconf b =>
  match b with
  | .const n => (Bit.const (!n), sconf.nextVarId, FFFormula.true)
  | .var _ => new_bit gconf sconf (FFTerm.sub (FFTerm.val 1) b.toTerm)

-- $r_i = a_i * b_i$
def calc_and {c : ZKConfig} : f_bin_calc_t c := fun gconf sconf b1 b2 =>
  match b1, b2 with
  | .const true, b | b, .const true => (b, sconf.nextVarId, FFFormula.true)
  | .const false, _ | _, .const false => (Bit.const false, sconf.nextVarId, FFFormula.true)
  | _, _ => new_bit gconf sconf (FFTerm.mul b1.toTerm b2.toTerm)

-- $r_i = a_i + b_i - a_i * b_i$
def calc_or {c : ZKConfig} : f_bin_calc_t c := fun gconf sconf b1 b2 =>
  match b1, b2 with
  | .const false, b | b, .const false => (b, sconf.nextVarId, FFFormula.true)
  | .const true, _ | _, .const true => (Bit.const true, sconf.nextVarId, FFFormula.true)
  | _, _ => new_bit gconf sconf
      (FFTerm.sub (FFTerm.add b1.toTerm b2.toTerm) (FFTerm.mul b1.toTerm b2.toTerm))

--  $r_i = a_i + b_i - 2 * a_i * b_i$
def calc_xor {c : ZKConfig} : f_bin_calc_t c := fun gconf sconf b1 b2 =>
  match b1, b2 with
  | .const false, b | b, .const false => (b, sconf.nextVarId, FFFormula.true)
  | .const true, b | b, .const true => calc_not gconf sconf b
  | _, _ => new_bit gconf sconf
      (FFTerm.sub (FFTerm.add b1.toTerm b2.toTerm)
        (FFTerm.mul (FFTerm.mul (FFTerm.val 2) b1.toTerm) b2.toTerm))

/- Complete a list of bits with zeros, up to n bits -/
def pad_bits (n : Nat) (bits : Bits) : Bits :=
  bits ++ List.replicate (n - bits.length) (Bit.const false)

/- Compute all the bits of the result, for two operands with the same number of bits -/
def seExprBinBitwise_aux {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (bits1 bits2 : Bits)
    (f_calc : f_bin_calc_t c)
  : Bits × Nat × FFFormula c :=
  match bits1, bits2 with
  | b1 :: bs1, b2 :: bs2 =>
    let (outBit, nextVarId, f) := f_calc gconf sconf b1 b2
    let (outBits, nextVarId', f') :=
      seExprBinBitwise_aux gconf { sconf with nextVarId := nextVarId } bs1 bs2 f_calc
    (outBit :: outBits, nextVarId', mkAnd f f')
  | _, _ => ([], sconf.nextVarId, FFFormula.true)

def seExprMonoBitwise_aux {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (bits : Bits)
    (f_calc : f_mono_calc_t c)
  : Bits × Nat × FFFormula c :=
  match bits with
  | b :: bs =>
    let (outBit, nextVarId, f) := f_calc gconf sconf b
    let (outBits, nextVarId', f') :=
      seExprMonoBitwise_aux gconf { sconf with nextVarId := nextVarId } bs f_calc
    (outBit :: outBits, nextVarId', mkAnd f f')
  | [] => ([], sconf.nextVarId, FFFormula.true)

/- The bits of a result can be stored, to be reused later, only if they are those of its value,
   i.e., if the number they represent is smaller than p. This is the case when bit k-1 is 0
   (or missing), because then the number is smaller than 2^(k-1), which is at most p. -/
def reusableBits (c : ZKConfig) (bits : Bits) : Option Bits :=
  match bits[c.k-1]? with
  | none => some bits
  | some (.const false) => some bits
  | some _ => none

/- The number that a list of bits represents, if all of them are constants -/
def constBits? (bits : Bits) : Option Nat :=
  match bits with
  | [] => some 0
  | .const b :: rest =>
    match constBits? rest with
    | some n => some (b.toNat + 2 * n)
    | none => none
  | .var _ :: _ => none

/- The last step of all bitwise operations: `spec` has the bits of the result, and `outFFVar` is a
   variable for its value. If all bits are constants, then the result is a constant and nothing
   else is needed. `ltP` indicates that the bits represent a number that is smaller than p. -/
def bitwiseResult {c : ZKConfig}
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (outFFVar : FFVar)
    (spec : BinExpanSpec c)
    (ltP : Bool := false)
  : ExprSpec c :=
  match constBits? spec.bits with
  | some n =>
    { outSymEnv := symEnv,
      f := FFFormula.true,
      nextVarId := sconf.nextVarId,
      result := SimpleSymVal.const n }
  | none =>
    { outSymEnv := spec.outSymEnv,
      f := mkAnd spec.f (to_sum spec.bits (FFTerm.var outFFVar)),
      nextVarId := spec.nextVarId,
      result := SimpleSymVal.ffvar
        ⟨outFFVar, if ltP then some spec.bits else reusableBits c spec.bits⟩ }

def seExprBinBitwise {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (e1 e2 : SimpleExpr c)
    (f_calc : f_bin_calc_t c)
    (ltP : Bool := false)
  : Except String (ExprSpec c) :=
  let outFFVar := sconf.nextVarId
  match binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | Except.error msg => Except.error msg
  | Except.ok spec1 =>
    match binexpn gconf { sconf with nextVarId := spec1.nextVarId } spec1.outSymEnv e2 with
    | Except.error msg => Except.error msg
    | Except.ok spec2 =>
      let n := max spec1.bits.length spec2.bits.length
      let (outBits, nextVarId, f) :=
        seExprBinBitwise_aux gconf { sconf with nextVarId := spec2.nextVarId }
          (pad_bits n spec1.bits) (pad_bits n spec2.bits) f_calc
      Except.ok (bitwiseResult sconf symEnv outFFVar
        { outSymEnv := spec2.outSymEnv,
          nextVarId := nextVarId,
          f := mkAnd spec1.f (mkAnd spec2.f f),
          bits := outBits } ltP)

def seExprMonoBitwise {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (e : SimpleExpr c)
    (f_calc : f_mono_calc_t c)
  : Except String (ExprSpec c) :=
  let outFFVar := sconf.nextVarId
  match binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e with
  | Except.error msg => Except.error msg
  | Except.ok spec =>
    -- there can be fewer than c.k bits, but the missing ones (0) must be negated as well
    let (outBits, nextVarId, f) :=
      seExprMonoBitwise_aux gconf { sconf with nextVarId := spec.nextVarId }
        (pad_bits c.k spec.bits) f_calc
    Except.ok (bitwiseResult sconf symEnv outFFVar
      { outSymEnv := spec.outSymEnv,
        nextVarId := nextVarId,
        f := mkAnd spec.f f,
        bits := outBits })

-- the result is not bigger than the operands, so it is smaller than p
def seExprBitwiseAND {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 e2 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  seExprBinBitwise gconf sconf symEnv e1 e2 calc_and (ltP := true)

def seExprBitwiseOR {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 e2 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  seExprBinBitwise gconf sconf symEnv e1 e2 calc_or

def seExprBitwiseXOR {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 e2 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  seExprBinBitwise gconf sconf symEnv e1 e2 calc_xor

def seExprBitwiseNOT {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  seExprMonoBitwise gconf sconf symEnv e1 calc_not

/- SHIFTS

The least significant bit is the first one in the list. When the shift amount is a constant, the
bits of the result are those of the first operand in other positions, so there is no need for new
variables. When it is greater than or equal to c.k all the bits are 0, and then the result is the
constant 0 (see bitwiseResult).
-/

/- Add n zeros at the beginning, and keep only the bits that still fit in c.k bits. There can be
   fewer than c.k bits. We use the minimum because n can be any value of the field. -/
def shl_bits (c : ZKConfig) (n : Nat) (bits : Bits) : Bits :=
  List.replicate (min n c.k) (Bit.const false) ++ bits.take (c.k - n)

/- Remove the first n bits -/
def shr_bits (n : Nat) (bits : Bits) : Bits := bits.drop n

/- Shift by a constant, f_shift computes the bits of the result from those of e1 -/
def seExprBitwiseConstShift {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (e1 : SimpleExpr c)
    (f_shift : Bits → Bits)
    (ltP : Bool := false)
  : Except String (ExprSpec c) :=
  let outFFVar := sconf.nextVarId
  match binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | Except.error msg => Except.error msg
  | Except.ok spec =>
    Except.ok (bitwiseResult sconf symEnv outFFVar { spec with bits := f_shift spec.bits } ltP)

/- SHIFTS BY AN AMOUNT THAT IS NOT A CONSTANT

* bit.shl s1 s2 (and in the same way bit.shr)
* k is the number of bits of the prime
* Let m be the smallest number such that k <= 2^m (see numOfShiftBits)
* Let [b_0,...,b_{m-1}] be the m lsb bits of s2, and Bs the k bits of s1

f := the formulas produced when bitifying s1 and s2
for i in [0,...,m-1] {
  Bs'  := shift Bs by 2^i
  Bs'' := a list of new bits
  FB := a formula stating that all new bits are boolean
  F1 := a formula stating that the bits of Bs'' and Bs' are equal
  F2 := a formula stating that the bits of Bs'' and Bs are equal
  f := f ∧ FB ∧ ite(b_i=1, F1, F2)
  Bs := Bs''
}

When s2 is at least k the result must be 0, so we do the same once more, to choose between the bits
of Bs and 0, using the condition (range s2 0 k-1).

As an optimization, there is a new bit only where the two alternatives are different, a step for
which b_i is a constant does not need new bits, and the last one is not needed when the other bits
of s2 are known to be 0.
-/

/- An if-then-else, without those that are trivially true. -/
def mkIte {c : ZKConfig} (cond f g : FFFormula c) : FFFormula c :=
  match f, g with
  | .true, .true => .true
  | _, _ => .ite cond f g

/- New bits for choosing between bits1 and bits2, which have the same length. It returns the bits,
   the next available variable id, a formula stating that the new bits are boolean, one stating that
   they are equal to those of bits1, and one stating that they are equal to those of bits2. -/
def ite_bits_aux {c : ZKConfig} (gconf : GlobalConfig c) (nextVarId : Nat) (bits1 bits2 : Bits)
  : Bits × Nat × FFFormula c × FFFormula c × FFFormula c :=
  match bits1, bits2 with
  | b1 :: bs1, b2 :: bs2 =>
    if b1 = b2 then
      let (bits, nextVarId', fb, f1, f2) := ite_bits_aux gconf nextVarId bs1 bs2
      (b1 :: bits, nextVarId', fb, f1, f2)
    else
      let v := nextVarId
      let (bits, nextVarId', fb, f1, f2) := ite_bits_aux gconf (nextVarId + 1) bs1 bs2
      (Bit.var v :: bits, nextVarId',
        mkAnd (bool_ffvar gconf v) fb,
        mkAnd (FFFormula.eq (FFTerm.var v) b1.toTerm) f1,
        mkAnd (FFFormula.eq (FFTerm.var v) b2.toTerm) f2)
  | _, _ => ([], nextVarId, FFFormula.true, FFFormula.true, FFFormula.true)

/- The bits of: if cond then bits1 else bits2 -/
def ite_bits {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (cond : FFFormula c) (bits1 bits2 : Bits) : Bits × Nat × FFFormula c :=
  let (bits, nextVarId, fb, f1, f2) := ite_bits_aux gconf sconf.nextVarId bits1 bits2
  (bits, nextVarId, mkAnd fb (mkIte cond f1 f2))

/- The number of bits that are needed for the numbers 0..k-1 -/
def numOfShiftBits (c : ZKConfig) : Nat := (c.k - 1).log2 + 1

/- The loop described above, f_shift computes the bits of a shift by a given amount. -/
def seExprBitwiseNonConstShift_loop {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (f_shift : Nat → Bits → Bits)
    (shiftAmountBits : Bits)
    (bitNum : Nat)
    (currValueBits : Bits)
  : Bits × Nat × FFFormula c :=
  match shiftAmountBits with
  | [] => (currValueBits, sconf.nextVarId, FFFormula.true)
  | .const false :: bs =>
    seExprBitwiseNonConstShift_loop gconf sconf f_shift bs (bitNum + 1) currValueBits
  | .const true :: bs =>
    seExprBitwiseNonConstShift_loop gconf sconf f_shift bs (bitNum + 1)
      (pad_bits c.k (f_shift (2 ^ bitNum) currValueBits))
  | .var b :: bs =>
    let (bits, nextVarId, f) := ite_bits gconf sconf
      (FFFormula.eq (FFTerm.var b) (FFTerm.val 1))
      (pad_bits c.k (f_shift (2 ^ bitNum) currValueBits)) currValueBits
    let (bits', nextVarId', f') := seExprBitwiseNonConstShift_loop gconf
      { sconf with nextVarId := nextVarId } f_shift bs (bitNum + 1) bits
    (bits', nextVarId', mkAnd f f')

/- All the bits of the result. v2 is the term of the shift amount, and amountBits are its bits. -/
def seExprBitwiseNonConstShift_aux {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (f_shift : Nat → Bits → Bits)
    (v2 : FFTerm c)
    (amountBits valueBits : Bits)
  : Bits × Nat × FFFormula c :=
  let zeros := List.replicate c.k (Bit.const false)
  let highBits := amountBits.drop (numOfShiftBits c)
  if Bit.const true ∈ highBits then
    (zeros, sconf.nextVarId, FFFormula.true)
  else
    let (bits, nextVarId, f) := seExprBitwiseNonConstShift_loop gconf sconf f_shift
      (amountBits.take (numOfShiftBits c)) 0 valueBits
    if ∀ b ∈ highBits, b = Bit.const false then
      (bits, nextVarId, f)
    else
      let (bits', nextVarId', f') := ite_bits gconf { sconf with nextVarId := nextVarId }
        (FFFormula.range v2 0 ((c.k - 1 : Nat) : FF c)) bits zeros
      (bits', nextVarId', mkAnd f f')

def seExprBitwiseNonConstShift {c : ZKConfig}
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (e1 e2 : SimpleExpr c)
    (f_shift : Nat → Bits → Bits)
    (ltP : Bool := false)
  : Except String (ExprSpec c) :=
  let outFFVar := sconf.nextVarId
  match resolveSimpleExpr symEnv e2 with
  | Except.error msg => Except.error msg
  | Except.ok v2 =>
    match binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
    | Except.error msg => Except.error msg
    | Except.ok spec1 =>
      match binexpn gconf { sconf with nextVarId := spec1.nextVarId } spec1.outSymEnv e2 with
      | Except.error msg => Except.error msg
      | Except.ok spec2 =>
        let (outBits, nextVarId, f) :=
          seExprBitwiseNonConstShift_aux gconf { sconf with nextVarId := spec2.nextVarId } f_shift
            (simpleSymValToTerm v2) spec2.bits (pad_bits c.k spec1.bits)
        Except.ok (bitwiseResult sconf symEnv outFFVar
          { outSymEnv := spec2.outSymEnv,
            nextVarId := nextVarId,
            f := mkAnd spec1.f (mkAnd spec2.f f),
            bits := outBits } ltP)

def seExprBitwiseSHL {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 e2 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  match tryEvalSimpleExprToFFValue symEnv e2 with
  | Except.error _ => seExprBitwiseNonConstShift gconf sconf symEnv e1 e2 (shl_bits c)
  | Except.ok v2 => seExprBitwiseConstShift gconf sconf symEnv e1 (shl_bits c v2.val)

-- the result is not bigger than the first operand, so it is smaller than p
def seExprBitwiseSHR {c : ZKConfig}
    (_md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (_specs : List (FuncSpec c))
    (e1 e2 : SimpleExpr c)
  : Except String (ExprSpec c) :=
  match tryEvalSimpleExprToFFValue symEnv e2 with
  | Except.error _ =>
    seExprBitwiseNonConstShift gconf sconf symEnv e1 e2 shr_bits (ltP := true)
  | Except.ok v2 => seExprBitwiseConstShift gconf sconf symEnv e1 (shr_bits v2.val) (ltP := true)

end Corellzk2smt.SymExec.BigStep
