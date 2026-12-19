import Llzk.FFConstraints.Basic

/- Size statistics of a constraint system, independent of how it is printed:
   number of variables, number of atomic constraints and term size.
   Annotations (`anno`) are transparent: they add nothing to the counts. -/

namespace Llzk.FFConstraints.Stats

open Llzk.FFConstraints.Basic

/- Counts for a term/formula/macro body. `calls` lists the macros it calls,
   with repetitions, to compute the expanded (inlined) counts. -/
structure Counts where
  atoms : Nat := 0         -- range, bool, eq, lt, gt, le, ge
  size : Nat := 0          -- nodes of terms and formulas (call: 1 + #args)
  calls : List String := []

def Counts.add (a b : Counts) : Counts :=
  { atoms := a.atoms + b.atoms, size := a.size + b.size, calls := a.calls ++ b.calls }

instance : Add Counts := ⟨Counts.add⟩

def node : Counts := { size := 1 }
def atom : Counts := { atoms := 1, size := 1 }

mutual

def countTerm {c : ZKConfig} : FFTerm c → Counts
  | .val _ | .var _ => node
  | .add a b | .sub a b | .mul a b => node + countTerm a + countTerm b
  | .neg a => node + countTerm a
  | .ite f t e => node + countFormula f + countTerm t + countTerm e

def countFormula {c : ZKConfig} : FFFormula c → Counts
  | .true | .false => node
  | .bool _ => atom
  | .range t _ _ => atom + countTerm t
  | .eq a b | .lt a b | .gt a b | .le a b | .ge a b => atom + countTerm a + countTerm b
  | .and a b | .or a b | .imply a b | .iff a b => node + countFormula a + countFormula b
  | .not a => node + countFormula a
  | .ite f t e => node + countFormula f + countFormula t + countFormula e
  | .call name args => { size := 1 + args.length, calls := [name] }
  | .anno a _ => countFormula a

end

structure FormulaStats where
  ffVars : Nat
  boolVars : Nat
  atoms : Nat              -- as written (each macro body counted once)
  size : Nat
  atomsExpanded : Nat      -- with every macro call inlined
  sizeExpanded : Nat

/- Static counts add up every macro body once. Expanded counts inline calls:
   expanded(m) = static(m) + Σ expanded(callee) over the calls in m.
   Callees are defined after their callers in `sys.macros` (main is first),
   so we process the list in reverse. -/
def computeStats {c : ZKConfig} (sys : FFConstraintSystem c) : FormulaStats := Id.run do
  let mut expanded : Std.HashMap String (Nat × Nat) := {}
  let mut atoms := 0
  let mut size := 0
  for m in sys.macros.reverse do
    let k := countFormula m.body
    atoms := atoms + k.atoms
    size := size + k.size
    let (ea, es) := k.calls.foldl (fun (a, s) n =>
      let (a', s') := expanded.getD n (0, 0); (a + a', s + s')) (k.atoms, k.size)
    expanded := expanded.insert m.name (ea, es)
  let (atomsE, sizeE) := expanded.getD sys.main (0, 0)
  let params := match sys.macros.find? (·.name == sys.main) with
    | some m => m.params
    | none => []
  let ffVars := params.countP (fun v => match v with | .inl _ => true | .inr _ => false)
  return { ffVars, boolVars := params.length - ffVars,
           atoms, size, atomsExpanded := atomsE, sizeExpanded := sizeE }

/- A stream that forwards to `s` and counts the bytes written into `ref`. -/
def countingStream (s : IO.FS.Stream) (ref : IO.Ref Nat) : IO.FS.Stream :=
  { s with
    putStr := fun str => do
      ref.modify (· + str.utf8ByteSize)
      s.putStr str
    write := fun b => do
      ref.modify (· + b.size)
      s.write b }

end Llzk.FFConstraints.Stats
