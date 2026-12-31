import Corellzk2smt.SymExec.Correctness.Lemmas
import Corellzk2smt.SymExec.Correctness.AssignmentCorrectness
import Corellzk2smt.SymExec.Correctness.ArrayCmdsCorrectness

/-!
`H_simple`'s conditional-form statement, given its own file so it's easy to find without wading
through `ProgCorrectness.lean`'s whole-program induction. `seSimpleCmd` dispatches to one of five
per-operation functions (`SymExec/Assignment.lean`/`ArrayCmds.lean`); this file's proof is pure
dispatch, routing each case to `AssignmentCorrectness.lean`/`ArrayCmdsCorrectness.lean`'s own
theorem for that operation -- `.assign` is fully proved (`seEvalAssignment_correct`), the four
array ops are still honest `sorry`s (permanent `"TBD"` stubs) -- no `sorry` lives directly in this
file anymore.
-/

namespace Corellzk2smt.SymExec.Correctness.SimpleCmdCorrectness

open Corellzk2smt.Config
open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Semantics.Basic
open Corellzk2smt.Language.Core.Semantics.BigStep
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.SymExec.BigStep
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.FFConstraints.Lemmas
open Corellzk2smt.Language.Core.Analysis.DefinedVars
open Corellzk2smt.SymExec.Correctness.Lemmas
open Corellzk2smt.SymExec.Correctness.AssignmentCorrectness
open Corellzk2smt.SymExec.Correctness.ArrayCmdsCorrectness
open Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness
open Corellzk2smt.SymExec.BinaryExpansion

/-- `H_simple`'s conditional-form statement, kept as a theorem (not an assumed parameter) so every
    consumer calls it by name rather than ever unfolding `seSimpleCmd` directly. Dispatches on
    `i`'s command: the five simple-command cases each reduce (via `evalSimpleCmd`/`seSimpleCmd`'s
    own definitional unfolding) to the matching per-operation theorem; every other command shape is
    unreachable in practice (the caller already filters to simple commands only) and is discharged
    vacuously, since both `evalSimpleCmd`/`seSimpleCmd` error on it. -/
theorem H_simple_holds {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (i : ComWithMD c) :
    TranslatesCorrectly gconf sconf specs (fun env => evalSimpleCmd gconf env i)
      (fun symEnv => seSimpleCmd gconf sconf symEnv specs i) := by
  match i with
  | .mk md cmd =>
    match cmd with
    | .assign id e =>
        have heq_c : (fun env => evalSimpleCmd gconf env (ComWithMD.mk md (Com.assign id e)))
            = (fun env => evalAssign md gconf env id e) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.assign id e)))
            = (fun symEnv => seEvalAssignment md gconf sconf symEnv specs id e) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seEvalAssignment_correct gconf specs sconf md id e
    | .new_array id size =>
        have heq_c : (fun env => evalSimpleCmd gconf env (ComWithMD.mk md (Com.new_array id size)))
            = (fun env => evalNewArray md gconf env id size) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.new_array id size)))
            = (fun symEnv => seNewArray md gconf sconf symEnv specs id size) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seNewArray_correct gconf specs sconf md id size
    | .read_array out a index =>
        have heq_c : (fun env => evalSimpleCmd gconf env
              (ComWithMD.mk md (Com.read_array out a index)))
            = (fun env => evalReadArray md gconf env out a index) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.read_array out a index)))
            = (fun symEnv => seReadArray md gconf sconf symEnv specs out a index) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seReadArray_correct gconf specs sconf md out a index
    | .write_array a index value =>
        have heq_c : (fun env => evalSimpleCmd gconf env
              (ComWithMD.mk md (Com.write_array a index value)))
            = (fun env => evalWriteArray md gconf env a index value) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.write_array a index value)))
            = (fun symEnv => seWriteArray md gconf sconf symEnv specs a index value) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seWriteArray_correct gconf specs sconf md a index value
    | .assert e =>
        have heq_c : (fun env => evalSimpleCmd gconf env (ComWithMD.mk md (Com.assert e)))
            = (fun env => evalAssert md gconf env e) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.assert e)))
            = (fun symEnv => seAssert md gconf sconf symEnv specs e) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seAssert_correct gconf specs sconf md e
    | .copy_array out a =>
        have heq_c : (fun env => evalSimpleCmd gconf env (ComWithMD.mk md (Com.copy_array out a)))
            = (fun env => evalCopyArray md gconf env out a) := by
          funext env; simp only [evalSimpleCmd]
        have heq_s : (fun symEnv => seSimpleCmd gconf sconf symEnv specs
              (ComWithMD.mk md (Com.copy_array out a)))
            = (fun symEnv => seCopyArray md gconf sconf symEnv specs out a) := by
          funext symEnv; simp only [seSimpleCmd]
        rw [heq_c, heq_s]
        exact seCopyArray_correct gconf specs sconf md out a
    | .if_stmt .. | .loop_exp .. | .loop .. | .func_call .. =>
        intro symEnv _hbelow spec hspec_eq
        simp only [seSimpleCmd] at hspec_eq
        simp at hspec_eq

/-- `H_simple_domain`'s conditional-form statement -- lets `Lemmas.lean`'s domain-of-defined family
    (and everything downstream) treat "whatever `seSimpleCmd` does to the symbolic env's domain" as
    an opaque hypothesis, so it never needs to unfold `seSimpleCmd`/`seEvalAssignment`/etc. itself.
    Dispatches the same way `H_simple_holds` does: the four array ops are still permanent `"TBD"`
    stubs, discharged vacuously; `.assign` only ever succeeds via `seEvalAssignmentConst`, which
    binds `id` to a constant in `outSymEnv` without touching any other key. -/
theorem H_simple_domain_holds {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (vars : VarIDSet) (md : CmdMD) (cmd : Com c)
    (hpre : ∀ id, id ∈ definedVarsCom vars cmd → symEnv.contains id) (spec : CmdsSpec c)
    (heq : seSimpleCmd gconf sconf symEnv specs (ComWithMD.mk md cmd) = Except.ok spec) :
    ∀ id, symEnv.contains id ↔ spec.outSymEnv.contains id := by
  match cmd with
  | .assign id e =>
      simp only [seSimpleCmd] at heq
      cases hconst : seEvalAssignmentConst md gconf sconf symEnv specs id e with
      | error msg =>
          simp only [seEvalAssignment, hconst] at heq
          simp only [seEvalAssignmentNonConst] at heq
          cases e with
          | bop op s1 s2 =>
              by_cases hop1 : op = BinOp.add
              · subst hop1
                cases hexpr : seEvalExpr md gconf sconf symEnv specs
                    (Expr.bop BinOp.add s1 s2) with
                | error msg' => rw [hexpr] at heq; simp at heq
                | ok exprSpec =>
                    simp only [seEvalAssignmentNonConst, hexpr] at heq
                    injection heq with heq
                    subst heq
                    obtain ⟨_v1, _v2, _hres1, _hres2, houtSymEnv, _hf⟩ :=
                      seEvalExpr_add_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                    intro id'
                    simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                      houtSymEnv]
                    by_cases heqid : id' = id
                    · have hcontains : symEnv.contains id :=
                        hpre id
                          (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                      simp [heqid, hcontains]
                    · simp [Ne.symm heqid]
              · by_cases hop2 : op = BinOp.sub
                · subst hop2
                  cases hexpr : seEvalExpr md gconf sconf symEnv specs
                      (Expr.bop BinOp.sub s1 s2) with
                  | error msg' => rw [hexpr] at heq; simp at heq
                  | ok exprSpec =>
                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                      injection heq with heq
                      subst heq
                      obtain ⟨_v1, _v2, _hres1, _hres2, houtSymEnv, _hf⟩ :=
                        seEvalExpr_sub_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                      intro id'
                      simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                        houtSymEnv]
                      by_cases heqid : id' = id
                      · have hcontains : symEnv.contains id :=
                          hpre id
                            (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                        simp [heqid, hcontains]
                      · simp [Ne.symm heqid]
                · by_cases hop3 : op = BinOp.mul
                  · subst hop3
                    cases hexpr : seEvalExpr md gconf sconf symEnv specs
                        (Expr.bop BinOp.mul s1 s2) with
                    | error msg' => rw [hexpr] at heq; simp at heq
                    | ok exprSpec =>
                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                        injection heq with heq
                        subst heq
                        obtain ⟨_v1, _v2, _hres1, _hres2, houtSymEnv, _hf⟩ :=
                          seEvalExpr_mul_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                        intro id'
                        simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                          houtSymEnv]
                        by_cases heqid : id' = id
                        · have hcontains : symEnv.contains id :=
                            hpre id
                              (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                          simp [heqid, hcontains]
                        · simp [Ne.symm heqid]
                  · by_cases hop4 : op = BinOp.div
                    · subst hop4
                      cases hexpr : seEvalExpr md gconf sconf symEnv specs
                          (Expr.bop BinOp.div s1 s2) with
                      | error msg' => rw [hexpr] at heq; simp at heq
                      | ok exprSpec =>
                          simp only [seEvalAssignmentNonConst, hexpr] at heq
                          injection heq with heq
                          subst heq
                          obtain ⟨_v1, _v2, _hres1, _hres2, houtSymEnv, _hf⟩ :=
                            seEvalExpr_div_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                          intro id'
                          simp only [Corellzk2smt.SymExec.Basic.setVar,
                            Std.TreeMap.contains_insert, houtSymEnv]
                          by_cases heqid : id' = id
                          · have hcontains : symEnv.contains id :=
                              hpre id
                                (by simp only [definedVarsCom]
                                    exact Std.TreeSet.mem_insert_self ..)
                            simp [heqid, hcontains]
                          · simp [Ne.symm heqid]
                    · by_cases hop5 : op = BinOp.pow
                      · subst hop5
                        cases hexpr : seEvalExpr md gconf sconf symEnv specs
                            (Expr.bop BinOp.pow s1 s2) with
                        | error msg' => rw [hexpr] at heq; simp at heq
                        | ok exprSpec =>
                            simp only [seEvalAssignmentNonConst, hexpr] at heq
                            injection heq with heq
                            subst heq
                            obtain ⟨_power, _base, _hpow, _hres1, houtSymEnv, _hf⟩ :=
                              seEvalExpr_pow_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                            intro id'
                            simp only [Corellzk2smt.SymExec.Basic.setVar,
                              Std.TreeMap.contains_insert, houtSymEnv]
                            by_cases heqid : id' = id
                            · have hcontains : symEnv.contains id :=
                                hpre id
                                  (by simp only [definedVarsCom]
                                      exact Std.TreeSet.mem_insert_self ..)
                              simp [heqid, hcontains]
                            · simp [Ne.symm heqid]
                      · by_cases hop6 : op = BinOp.uidiv
                        · subst hop6
                          cases hexpr : seEvalExpr md gconf sconf symEnv specs
                              (Expr.bop BinOp.uidiv s1 s2) with
                          | error msg' => rw [hexpr] at heq; simp at heq
                          | ok exprSpec =>
                              simp only [seEvalAssignmentNonConst, hexpr] at heq
                              injection heq with heq
                              subst heq
                              obtain ⟨houtSymEnv, _hnames⟩ :=
                                seEvalExpr_uidiv_facts md gconf sconf symEnv specs s1 s2 exprSpec
                                  hexpr
                              intro id'
                              simp only [Corellzk2smt.SymExec.Basic.setVar,
                                Std.TreeMap.contains_insert, houtSymEnv]
                              by_cases heqid : id' = id
                              · have hcontains : symEnv.contains id :=
                                  hpre id
                                    (by simp only [definedVarsCom]
                                        exact Std.TreeSet.mem_insert_self ..)
                                simp [heqid, hcontains]
                              · simp [Ne.symm heqid]
                        · by_cases hop7 : op = BinOp.uimod
                          · subst hop7
                            cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                (Expr.bop BinOp.uimod s1 s2) with
                            | error msg' => rw [hexpr] at heq; simp at heq
                            | ok exprSpec =>
                                simp only [seEvalAssignmentNonConst, hexpr] at heq
                                injection heq with heq
                                subst heq
                                obtain ⟨houtSymEnv, _hnames⟩ :=
                                  seEvalExpr_uimod_facts md gconf sconf symEnv specs s1 s2
                                    exprSpec hexpr
                                intro id'
                                simp only [Corellzk2smt.SymExec.Basic.setVar,
                                  Std.TreeMap.contains_insert, houtSymEnv]
                                by_cases heqid : id' = id
                                · have hcontains : symEnv.contains id :=
                                    hpre id
                                      (by simp only [definedVarsCom]
                                          exact Std.TreeSet.mem_insert_self ..)
                                  simp [heqid, hcontains]
                                · simp [Ne.symm heqid]
                          · by_cases hop8 : op = BinOp.eq
                            · subst hop8
                              cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                  (Expr.bop BinOp.eq s1 s2) with
                              | error msg' => rw [hexpr] at heq; simp at heq
                              | ok exprSpec =>
                                  simp only [seEvalAssignmentNonConst, hexpr] at heq
                                  injection heq with heq
                                  subst heq
                                  obtain ⟨_v1, _v2, _fbool, _hres1, _hres2, _hbool, houtSymEnv,
                                      _hf⟩ :=
                                    seEvalExpr_eq_eq md gconf sconf symEnv specs s1 s2 exprSpec
                                      hexpr
                                  intro id'
                                  simp only [Corellzk2smt.SymExec.Basic.setVar,
                                    Std.TreeMap.contains_insert, houtSymEnv]
                                  by_cases heqid : id' = id
                                  · have hcontains : symEnv.contains id :=
                                      hpre id
                                        (by simp only [definedVarsCom]
                                            exact Std.TreeSet.mem_insert_self ..)
                                    simp [heqid, hcontains]
                                  · simp [Ne.symm heqid]
                            · by_cases hop9 : op = BinOp.neq
                              · subst hop9
                                cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                    (Expr.bop BinOp.neq s1 s2) with
                                | error msg' => rw [hexpr] at heq; simp at heq
                                | ok exprSpec =>
                                    simp only [seEvalAssignmentNonConst, hexpr] at heq
                                    injection heq with heq
                                    subst heq
                                    obtain ⟨_v1, _v2, _fbool, _hres1, _hres2, _hbool, houtSymEnv,
                                        _hf⟩ :=
                                      seEvalExpr_neq_eq md gconf sconf symEnv specs s1 s2 exprSpec
                                        hexpr
                                    intro id'
                                    simp only [Corellzk2smt.SymExec.Basic.setVar,
                                      Std.TreeMap.contains_insert, houtSymEnv]
                                    by_cases heqid : id' = id
                                    · have hcontains : symEnv.contains id :=
                                        hpre id
                                          (by simp only [definedVarsCom]
                                              exact Std.TreeSet.mem_insert_self ..)
                                      simp [heqid, hcontains]
                                    · simp [Ne.symm heqid]
                              · by_cases hop10 : op = BinOp.bor
                                · subst hop10
                                  cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                      (Expr.bop BinOp.bor s1 s2) with
                                  | error msg' => rw [hexpr] at heq; simp at heq
                                  | ok exprSpec =>
                                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                                      injection heq with heq
                                      subst heq
                                      obtain ⟨_v1, _v2, _fbool, _hres1, _hres2, _hbool,
                                          houtSymEnv, _hf⟩ :=
                                        seEvalExpr_bor_eq md gconf sconf symEnv specs s1 s2
                                          exprSpec hexpr
                                      intro id'
                                      simp only [Corellzk2smt.SymExec.Basic.setVar,
                                        Std.TreeMap.contains_insert, houtSymEnv]
                                      by_cases heqid : id' = id
                                      · have hcontains : symEnv.contains id :=
                                          hpre id
                                            (by simp only [definedVarsCom]
                                                exact Std.TreeSet.mem_insert_self ..)
                                        simp [heqid, hcontains]
                                      · simp [Ne.symm heqid]
                                · by_cases hop11 : op = BinOp.band
                                  · subst hop11
                                    cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                        (Expr.bop BinOp.band s1 s2) with
                                    | error msg' => rw [hexpr] at heq; simp at heq
                                    | ok exprSpec =>
                                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                                        injection heq with heq
                                        subst heq
                                        obtain ⟨_v1, _v2, _fbool, _hres1, _hres2, _hbool,
                                            houtSymEnv, _hf⟩ :=
                                          seEvalExpr_band_eq md gconf sconf symEnv specs s1 s2
                                            exprSpec hexpr
                                        intro id'
                                        simp only [Corellzk2smt.SymExec.Basic.setVar,
                                          Std.TreeMap.contains_insert, houtSymEnv]
                                        by_cases heqid : id' = id
                                        · have hcontains : symEnv.contains id :=
                                            hpre id
                                              (by simp only [definedVarsCom]
                                                  exact Std.TreeSet.mem_insert_self ..)
                                          simp [heqid, hcontains]
                                        · simp [Ne.symm heqid]
                                  · by_cases hop12 : op = BinOp.lt
                                    · subst hop12
                                      cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                          (Expr.bop BinOp.lt s1 s2) with
                                      | error msg' => rw [hexpr] at heq; simp at heq
                                      | ok exprSpec =>
                                          simp only [seEvalAssignmentNonConst, hexpr] at heq
                                          injection heq with heq
                                          subst heq
                                          obtain ⟨houtSymEnv, _hnames⟩ :=
                                            seEvalExpr_lt_facts md gconf sconf symEnv specs s1 s2
                                              exprSpec hexpr
                                          intro id'
                                          simp only [Corellzk2smt.SymExec.Basic.setVar,
                                            Std.TreeMap.contains_insert, houtSymEnv]
                                          by_cases heqid : id' = id
                                          · have hcontains : symEnv.contains id :=
                                              hpre id
                                                (by simp only [definedVarsCom]
                                                    exact Std.TreeSet.mem_insert_self ..)
                                            simp [heqid, hcontains]
                                          · simp [Ne.symm heqid]
                                    · by_cases hop13 : op = BinOp.gt
                                      · subst hop13
                                        cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                            (Expr.bop BinOp.gt s1 s2) with
                                        | error msg' => rw [hexpr] at heq; simp at heq
                                        | ok exprSpec =>
                                            simp only [seEvalAssignmentNonConst, hexpr] at heq
                                            injection heq with heq
                                            subst heq
                                            obtain ⟨houtSymEnv, _hnames⟩ :=
                                              seEvalExpr_gt_facts md gconf sconf symEnv specs s1 s2
                                                exprSpec hexpr
                                            intro id'
                                            simp only [Corellzk2smt.SymExec.Basic.setVar,
                                              Std.TreeMap.contains_insert, houtSymEnv]
                                            by_cases heqid : id' = id
                                            · have hcontains : symEnv.contains id :=
                                                hpre id
                                                  (by simp only [definedVarsCom]
                                                      exact Std.TreeSet.mem_insert_self ..)
                                              simp [heqid, hcontains]
                                            · simp [Ne.symm heqid]
                                      · by_cases hop14 : op = BinOp.le
                                        · subst hop14
                                          cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                              (Expr.bop BinOp.le s1 s2) with
                                          | error msg' => rw [hexpr] at heq; simp at heq
                                          | ok exprSpec =>
                                              simp only [seEvalAssignmentNonConst, hexpr] at heq
                                              injection heq with heq
                                              subst heq
                                              obtain ⟨houtSymEnv, _hnames⟩ :=
                                                seEvalExpr_le_facts md gconf sconf symEnv specs s1
                                                  s2 exprSpec hexpr
                                              intro id'
                                              simp only [Corellzk2smt.SymExec.Basic.setVar,
                                                Std.TreeMap.contains_insert, houtSymEnv]
                                              by_cases heqid : id' = id
                                              · have hcontains : symEnv.contains id :=
                                                  hpre id
                                                    (by simp only [definedVarsCom]
                                                        exact Std.TreeSet.mem_insert_self ..)
                                                simp [heqid, hcontains]
                                              · simp [Ne.symm heqid]
                                        · by_cases hop15 : op = BinOp.ge
                                          · subst hop15
                                            cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                                (Expr.bop BinOp.ge s1 s2) with
                                            | error msg' => rw [hexpr] at heq; simp at heq
                                            | ok exprSpec =>
                                                simp only [seEvalAssignmentNonConst,
                                                  hexpr] at heq
                                                injection heq with heq
                                                subst heq
                                                obtain ⟨houtSymEnv, _hnames⟩ :=
                                                  seEvalExpr_ge_facts md gconf sconf symEnv specs
                                                    s1 s2 exprSpec hexpr
                                                intro id'
                                                simp only [Corellzk2smt.SymExec.Basic.setVar,
                                                  Std.TreeMap.contains_insert, houtSymEnv]
                                                by_cases heqid : id' = id
                                                · have hcontains : symEnv.contains id :=
                                                    hpre id
                                                      (by simp only [definedVarsCom]
                                                          exact Std.TreeSet.mem_insert_self ..)
                                                  simp [heqid, hcontains]
                                                · simp [Ne.symm heqid]
                                          · cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                                (Expr.bop op s1 s2) with
                                            | error msg' => rw [hexpr] at heq; simp at heq
                                            | ok exprSpec =>
                                                simp only [seEvalAssignmentNonConst, hexpr] at heq
                                                injection heq with heq
                                                subst heq
                                                have hdom := (
                                                  seEvalExpr_bitwise_facts md gconf sconf symEnv
                                                    specs op hop1 hop2 hop3 hop4 hop5 hop6 hop7
                                                    hop8 hop9 hop10 hop11 hop12 hop13 hop14
                                                    hop15 s1 s2 exprSpec hexpr).1
                                                intro id'
                                                simp only [Corellzk2smt.SymExec.Basic.setVar,
                                                  Std.TreeMap.contains_insert, hdom]
                                                by_cases heqid : id' = id
                                                · have hcontains : symEnv.contains id :=
                                                    hpre id
                                                      (by simp only [definedVarsCom]
                                                          exact Std.TreeSet.mem_insert_self ..)
                                                  simp [heqid, hcontains]
                                                · simp [Ne.symm heqid]
          | uop op s =>
              cases op with
              | neg =>
                  cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.neg s) with
                  | error msg' => rw [hexpr] at heq; simp at heq
                  | ok exprSpec =>
                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                      injection heq with heq
                      subst heq
                      obtain ⟨_v, _hresv, houtSymEnv, _hf⟩ :=
                        seEvalExpr_neg_eq md gconf sconf symEnv specs s exprSpec hexpr
                      intro id'
                      simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                        houtSymEnv]
                      by_cases heqid : id' = id
                      · have hcontains : symEnv.contains id :=
                          hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                        simp [heqid, hcontains]
                      · simp [Ne.symm heqid]
              | bneg =>
                  cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.bneg s) with
                  | error msg' => rw [hexpr] at heq; simp at heq
                  | ok exprSpec =>
                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                      injection heq with heq
                      subst heq
                      obtain ⟨_v, _fbool, _hresv, _hbool, houtSymEnv, _hf⟩ :=
                        seEvalExpr_bneg_eq md gconf sconf symEnv specs s exprSpec hexpr
                      intro id'
                      simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                        houtSymEnv]
                      by_cases heqid : id' = id
                      · have hcontains : symEnv.contains id :=
                          hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                        simp [heqid, hcontains]
                      · simp [Ne.symm heqid]
              | not =>
                  cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.not s) with
                  | error msg' => rw [hexpr] at heq; simp at heq
                  | ok exprSpec =>
                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                      injection heq with heq
                      subst heq
                      have hdom := (
                        seEvalExpr_not_facts md gconf sconf symEnv specs s exprSpec hexpr).1
                      intro id'
                      simp only [Corellzk2smt.SymExec.Basic.setVar,
                        Std.TreeMap.contains_insert, hdom]
                      by_cases heqid : id' = id
                      · have hcontains : symEnv.contains id :=
                          hpre id
                            (by simp only [definedVarsCom]
                                exact Std.TreeSet.mem_insert_self ..)
                        simp [heqid, hcontains]
                      · simp [Ne.symm heqid]
          | id s =>
              cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.id s) with
              | error msg' => rw [hexpr] at heq; simp at heq
              | ok exprSpec =>
                  simp only [seEvalAssignmentNonConst, hexpr] at heq
                  injection heq with heq
                  subst heq
                  obtain ⟨houtSymEnv, _hnames⟩ :=
                    seEvalExpr_id_eq md gconf sconf symEnv specs s exprSpec hexpr
                  intro id'
                  simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert,
                    houtSymEnv]
                  by_cases heqid : id' = id
                  · have hcontains : symEnv.contains id :=
                      hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                    simp [heqid, hcontains]
                  · simp [Ne.symm heqid]
      | ok spec' =>
          simp only [seEvalAssignment, hconst] at heq
          injection heq with heq
          subst heq
          simp only [seEvalAssignmentConst] at hconst
          cases hev : Corellzk2smt.SymExec.BigStep.evalExpr md gconf sconf symEnv specs id e with
          | error msg => rw [hev] at hconst; simp at hconst
          | ok r =>
              rw [hev] at hconst
              injection hconst with hconst
              subst hconst
              intro id'
              simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert]
              by_cases heqid : id' = id
              · have hcontains : symEnv.contains id :=
                  hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                simp [heqid, hcontains]
              · simp [Ne.symm heqid]
  | .new_array id size =>
      simp only [seSimpleCmd] at heq
      cases hsize : tryEvalSimpleExprToFFValue symEnv size with
      | error msg => simp [seNewArray, hsize] at heq
      | ok sizeValue =>
          cases hnew : gconf.sym_exec.new_var_array_new with
          | true =>
              simp only [seNewArray, hsize, hnew] at heq
              injection heq with heq
              subst heq
              intro id'
              simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert]
              by_cases heqid : id' = id
              · have hcontains : symEnv.contains id :=
                  hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                simp [heqid, hcontains]
              · simp [Ne.symm heqid]
          | false =>
              simp only [seNewArray, hsize, hnew] at heq
              injection heq with heq
              subst heq
              intro id'
              simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert]
              by_cases heqid : id' = id
              · have hcontains : symEnv.contains id :=
                  hpre id (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
                simp [heqid, hcontains]
              · simp [Ne.symm heqid]
  | .read_array out a index =>
      simp only [seSimpleCmd] at heq
      rcases seReadArray_ok md gconf sconf symEnv specs out a index spec heq with hconst | hnc
      case inr =>
          obtain ⟨_, _, _, _, rfl⟩ :=
            seReadArrayNonConstantIdx_ok md gconf sconf symEnv specs out a index spec hnc
          intro id'
          simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert]
          by_cases heqid : id' = out
          · have hcontains : symEnv.contains out :=
              hpre out (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
            simp [heqid, hcontains]
          · simp [Ne.symm heqid]
      case inl =>
          simp only [seReadArrayConstantIdx] at hconst
          cases hidx : tryEvalSimpleExprToFFValue symEnv index with
          | error msg => rw [hidx] at hconst; simp at hconst
          | ok indexValue =>
              rw [hidx] at hconst
              cases hg : symEnv.get? a with
              | none =>
                  simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg]
                    at hconst
              | some symVal =>
                  cases symVal with
                  | simple sv =>
                      simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
                        hg] at hconst
                  | array arr =>
                      by_cases h : indexValue.val < arr.size
                      · simp only [Corellzk2smt.SymExec.Basic.getVar,
                          ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h] at hconst
                        cases hnew : gconf.sym_exec.new_var_array_read with
                        | true =>
                            simp only [hnew] at hconst
                            injection hconst with hconst
                            subst hconst
                            intro id'
                            simp only [Corellzk2smt.SymExec.Basic.setVar,
                              Std.TreeMap.contains_insert]
                            by_cases heqid : id' = out
                            · have hcontains : symEnv.contains out :=
                                hpre out
                                  (by simp only [definedVarsCom]
                                      exact Std.TreeSet.mem_insert_self ..)
                              simp [heqid, hcontains]
                            · simp [Ne.symm heqid]
                        | false =>
                            simp only [hnew] at hconst
                            injection hconst with hconst
                            subst hconst
                            intro id'
                            simp only [Corellzk2smt.SymExec.Basic.setVar,
                              Std.TreeMap.contains_insert]
                            by_cases heqid : id' = out
                            · have hcontains : symEnv.contains out :=
                                hpre out
                                  (by simp only [definedVarsCom]
                                      exact Std.TreeSet.mem_insert_self ..)
                              simp [heqid, hcontains]
                            · simp [Ne.symm heqid]
                      · simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
                          hg, dif_neg h] at hconst
  | .write_array a index value =>
      simp only [seSimpleCmd] at heq
      cases hconst : seWriteArrayConstantIdx md gconf sconf symEnv specs a index value with
      | error msg =>
          simp [seWriteArray, hconst, seWriteArrayNonConstantIdx] at heq
      | ok spec' =>
          simp only [seWriteArray, hconst] at heq
          injection heq with heq
          subst heq
          simp only [seWriteArrayConstantIdx] at hconst
          cases hidx : tryEvalSimpleExprToFFValue symEnv index with
          | error msg => rw [hidx] at hconst; simp at hconst
          | ok indexValue =>
              rw [hidx] at hconst
              cases hg : symEnv.get? a with
              | none =>
                  simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg]
                    at hconst
              | some symVal =>
                  cases symVal with
                  | simple sv =>
                      simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
                        hg] at hconst
                  | array arr =>
                      by_cases h : indexValue.val < arr.size
                      · cases hval : resolveSimpleExpr symEnv value with
                        | error msg =>
                            simp [Corellzk2smt.SymExec.Basic.getVar,
                              ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval] at hconst
                        | ok v =>
                            have hcontains : symEnv.contains a :=
                              (Corellzk2smt.SymExec.Correctness.Lemmas.contains_iff_get?_isSome
                                symEnv a).mpr ⟨SymValue.array arr, hg⟩
                            cases hnew : gconf.sym_exec.new_var_array_write with
                            | true =>
                                simp only [Corellzk2smt.SymExec.Basic.getVar,
                                  ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval,
                                  hnew] at hconst
                                injection hconst with hconst
                                subst hconst
                                intro id'
                                simp only [Corellzk2smt.SymExec.Basic.setVar,
                                  Std.TreeMap.contains_insert]
                                by_cases heqid : id' = a
                                · simp [heqid, hcontains]
                                · simp [Ne.symm heqid]
                            | false =>
                                simp only [Corellzk2smt.SymExec.Basic.getVar,
                                  ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval,
                                  hnew] at hconst
                                injection hconst with hconst
                                subst hconst
                                intro id'
                                simp only [Corellzk2smt.SymExec.Basic.setVar,
                                  Std.TreeMap.contains_insert]
                                by_cases heqid : id' = a
                                · simp [heqid, hcontains]
                                · simp [Ne.symm heqid]
                      · simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
                          hg, dif_neg h] at hconst
  | .assert e =>
      simp only [seSimpleCmd, seAssert] at heq
      cases hr : resolveSimpleExpr symEnv e with
      | error msg => simp [hr] at heq
      | ok sv =>
          simp only [hr] at heq
          injection heq with heq
          subst heq
          exact fun _ => Iff.rfl
  | .copy_array out a =>
      simp only [seSimpleCmd] at heq
      cases hg : symEnv.get? a with
      | none =>
          simp [seCopyArray, Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
            hg] at heq
      | some v =>
          simp only [seCopyArray, Corellzk2smt.SymExec.Basic.getVar,
            ← Std.TreeMap.get?_eq_getElem?, hg] at heq
          injection heq with heq
          subst heq
          intro id'
          simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.contains_insert]
          by_cases heqid : id' = out
          · have hcontains : symEnv.contains out :=
              hpre out (by simp only [definedVarsCom]; exact Std.TreeSet.mem_insert_self ..)
            simp [heqid, hcontains]
          · simp [Ne.symm heqid]
  | .if_stmt .. | .loop_exp .. | .loop .. | .func_call .. =>
      simp [seSimpleCmd] at heq

/-- `H_simple_names_below`'s conditional-form statement -- the `FormulaNamesBelow` analogue of
    `H_simple_domain_holds` above, for the same reason (keep `Lemmas.lean`'s `_names_below` family
    from ever unfolding `seSimpleCmd` itself). Same dispatch as `H_simple_domain_holds`: `.assign`
    only ever succeeds via `seEvalAssignmentConst`, whose formula is always `FFFormula.true`. -/
theorem H_simple_names_below_holds {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (badName : String) (sconf : SymExecConfig c) (symEnv : SymEnv c)
    (i : ComWithMD c) (spec : CmdsSpec c)
    (heq : seSimpleCmd gconf sconf symEnv specs i = Except.ok spec) :
    FormulaNamesBelow spec.f badName := by
  match i with
  | .mk md cmd =>
    match cmd with
    | .assign id e =>
        simp only [seSimpleCmd] at heq
        cases hconst : seEvalAssignmentConst md gconf sconf symEnv specs id e with
        | error msg =>
            simp only [seEvalAssignment, hconst] at heq
            simp only [seEvalAssignmentNonConst] at heq
            cases e with
            | bop op s1 s2 =>
                by_cases hop1 : op = BinOp.add
                · subst hop1
                  cases hexpr : seEvalExpr md gconf sconf symEnv specs
                      (Expr.bop BinOp.add s1 s2) with
                  | error msg' => rw [hexpr] at heq; simp at heq
                  | ok exprSpec =>
                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                      injection heq with heq
                      subst heq
                      obtain ⟨v1, v2, _hres1, _hres2, _houtSymEnv, hf⟩ :=
                        seEvalExpr_add_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                      rw [hf]
                      cases v1 <;> cases v2 <;> exact ⟨trivial, trivial, trivial⟩
                · by_cases hop2 : op = BinOp.sub
                  · subst hop2
                    cases hexpr : seEvalExpr md gconf sconf symEnv specs
                        (Expr.bop BinOp.sub s1 s2) with
                    | error msg' => rw [hexpr] at heq; simp at heq
                    | ok exprSpec =>
                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                        injection heq with heq
                        subst heq
                        obtain ⟨v1, v2, _hres1, _hres2, _houtSymEnv, hf⟩ :=
                          seEvalExpr_sub_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                        rw [hf]
                        cases v1 <;> cases v2 <;> exact ⟨trivial, trivial, trivial⟩
                  · by_cases hop3 : op = BinOp.mul
                    · subst hop3
                      cases hexpr : seEvalExpr md gconf sconf symEnv specs
                          (Expr.bop BinOp.mul s1 s2) with
                      | error msg' => rw [hexpr] at heq; simp at heq
                      | ok exprSpec =>
                          simp only [seEvalAssignmentNonConst, hexpr] at heq
                          injection heq with heq
                          subst heq
                          obtain ⟨v1, v2, _hres1, _hres2, _houtSymEnv, hf⟩ :=
                            seEvalExpr_mul_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                          rw [hf]
                          cases v1 <;> cases v2 <;> exact ⟨trivial, trivial, trivial⟩
                    · by_cases hop4 : op = BinOp.div
                      · subst hop4
                        cases hexpr : seEvalExpr md gconf sconf symEnv specs
                            (Expr.bop BinOp.div s1 s2) with
                        | error msg' => rw [hexpr] at heq; simp at heq
                        | ok exprSpec =>
                            simp only [seEvalAssignmentNonConst, hexpr] at heq
                            injection heq with heq
                            subst heq
                            obtain ⟨v1, v2, _hres1, _hres2, _houtSymEnv, hf⟩ :=
                              seEvalExpr_div_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                            rw [hf]
                            cases v1 <;> cases v2 <;>
                              simp [FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm]
                      · by_cases hop5 : op = BinOp.pow
                        · subst hop5
                          cases hexpr : seEvalExpr md gconf sconf symEnv specs
                              (Expr.bop BinOp.pow s1 s2) with
                          | error msg' => rw [hexpr] at heq; simp at heq
                          | ok exprSpec =>
                              simp only [seEvalAssignmentNonConst, hexpr] at heq
                              injection heq with heq
                              subst heq
                              obtain ⟨power, base, _hpow, _hres1, _houtSymEnv, hf⟩ :=
                                seEvalExpr_pow_eq md gconf sconf symEnv specs s1 s2 exprSpec hexpr
                              rw [hf]
                              have hbaseNames : TermNamesBelow (simpleSymValToTerm base)
                                  badName := by
                                cases base <;> simp [simpleSymValToTerm, TermNamesBelow]
                              refine ⟨trivial, ?_⟩
                              induction power.val with
                              | zero => simp [ffTermPow, TermNamesBelow]
                              | succ n ih => simp [ffTermPow, TermNamesBelow, hbaseNames, ih]
                        · by_cases hop6 : op = BinOp.uidiv
                          · subst hop6
                            cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                (Expr.bop BinOp.uidiv s1 s2) with
                            | error msg' => rw [hexpr] at heq; simp at heq
                            | ok exprSpec =>
                                simp only [seEvalAssignmentNonConst, hexpr] at heq
                                injection heq with heq
                                subst heq
                                obtain ⟨_houtSymEnv, hnames⟩ :=
                                  seEvalExpr_uidiv_facts md gconf sconf symEnv specs s1 s2
                                    exprSpec hexpr
                                exact hnames badName
                          · by_cases hop7 : op = BinOp.uimod
                            · subst hop7
                              cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                  (Expr.bop BinOp.uimod s1 s2) with
                              | error msg' => rw [hexpr] at heq; simp at heq
                              | ok exprSpec =>
                                  simp only [seEvalAssignmentNonConst, hexpr] at heq
                                  injection heq with heq
                                  subst heq
                                  obtain ⟨_houtSymEnv, hnames⟩ :=
                                    seEvalExpr_uimod_facts md gconf sconf symEnv specs s1 s2
                                      exprSpec hexpr
                                  exact hnames badName
                            · by_cases hop8 : op = BinOp.eq
                              · subst hop8
                                cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                    (Expr.bop BinOp.eq s1 s2) with
                                | error msg' => rw [hexpr] at heq; simp at heq
                                | ok exprSpec =>
                                    simp only [seEvalAssignmentNonConst, hexpr] at heq
                                    injection heq with heq
                                    subst heq
                                    obtain ⟨v1, v2, fbool, _hres1, _hres2, hbool, _houtSymEnv,
                                        hf⟩ :=
                                      seEvalExpr_eq_eq md gconf sconf symEnv specs s1 s2 exprSpec
                                        hexpr
                                    rw [hf]
                                    refine ⟨?_,
                                      FormulaNamesBelow_bool_ffterm_var gconf sconf
                                        sconf.nextVarId fbool hbool badName⟩
                                    cases v1 <;> cases v2 <;>
                                      simp [FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm]
                              · by_cases hop9 : op = BinOp.neq
                                · subst hop9
                                  cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                      (Expr.bop BinOp.neq s1 s2) with
                                  | error msg' => rw [hexpr] at heq; simp at heq
                                  | ok exprSpec =>
                                      simp only [seEvalAssignmentNonConst, hexpr] at heq
                                      injection heq with heq
                                      subst heq
                                      obtain ⟨v1, v2, fbool, _hres1, _hres2, hbool, _houtSymEnv,
                                          hf⟩ :=
                                        seEvalExpr_neq_eq md gconf sconf symEnv specs s1 s2
                                          exprSpec hexpr
                                      rw [hf]
                                      refine ⟨?_,
                                        FormulaNamesBelow_bool_ffterm_var gconf sconf
                                          sconf.nextVarId fbool hbool badName⟩
                                      cases v1 <;> cases v2 <;>
                                        simp [FormulaNamesBelow, TermNamesBelow,
                                          simpleSymValToTerm]
                                · by_cases hop10 : op = BinOp.bor
                                  · subst hop10
                                    cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                        (Expr.bop BinOp.bor s1 s2) with
                                    | error msg' => rw [hexpr] at heq; simp at heq
                                    | ok exprSpec =>
                                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                                        injection heq with heq
                                        subst heq
                                        obtain ⟨v1, v2, fbool, _hres1, _hres2, hbool,
                                            _houtSymEnv, hf⟩ :=
                                          seEvalExpr_bor_eq md gconf sconf symEnv specs s1 s2
                                            exprSpec hexpr
                                        rw [hf]
                                        refine ⟨?_,
                                          FormulaNamesBelow_bool_ffterm_var gconf sconf
                                            sconf.nextVarId fbool hbool badName⟩
                                        cases v1 <;> cases v2 <;>
                                          simp [FormulaNamesBelow, TermNamesBelow,
                                            simpleSymValToTerm]
                                  · by_cases hop11 : op = BinOp.band
                                    · subst hop11
                                      cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                          (Expr.bop BinOp.band s1 s2) with
                                      | error msg' => rw [hexpr] at heq; simp at heq
                                      | ok exprSpec =>
                                          simp only [seEvalAssignmentNonConst, hexpr] at heq
                                          injection heq with heq
                                          subst heq
                                          obtain ⟨v1, v2, fbool, _hres1, _hres2, hbool,
                                              _houtSymEnv, hf⟩ :=
                                            seEvalExpr_band_eq md gconf sconf symEnv specs s1 s2
                                              exprSpec hexpr
                                          rw [hf]
                                          refine ⟨?_,
                                            FormulaNamesBelow_bool_ffterm_var gconf sconf
                                              sconf.nextVarId fbool hbool badName⟩
                                          cases v1 <;> cases v2 <;>
                                            simp [FormulaNamesBelow, TermNamesBelow,
                                              simpleSymValToTerm]
                                    · by_cases hop12 : op = BinOp.lt
                                      · subst hop12
                                        cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                            (Expr.bop BinOp.lt s1 s2) with
                                        | error msg' => rw [hexpr] at heq; simp at heq
                                        | ok exprSpec =>
                                            simp only [seEvalAssignmentNonConst, hexpr] at heq
                                            injection heq with heq
                                            subst heq
                                            obtain ⟨_houtSymEnv, hnames⟩ :=
                                              seEvalExpr_lt_facts md gconf sconf symEnv specs s1 s2
                                                exprSpec hexpr
                                            exact hnames badName
                                      · by_cases hop13 : op = BinOp.gt
                                        · subst hop13
                                          cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                              (Expr.bop BinOp.gt s1 s2) with
                                          | error msg' => rw [hexpr] at heq; simp at heq
                                          | ok exprSpec =>
                                              simp only [seEvalAssignmentNonConst, hexpr] at heq
                                              injection heq with heq
                                              subst heq
                                              obtain ⟨_houtSymEnv, hnames⟩ :=
                                                seEvalExpr_gt_facts md gconf sconf symEnv specs s1
                                                  s2 exprSpec hexpr
                                              exact hnames badName
                                        · by_cases hop14 : op = BinOp.le
                                          · subst hop14
                                            cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                                (Expr.bop BinOp.le s1 s2) with
                                            | error msg' => rw [hexpr] at heq; simp at heq
                                            | ok exprSpec =>
                                                simp only [seEvalAssignmentNonConst,
                                                  hexpr] at heq
                                                injection heq with heq
                                                subst heq
                                                obtain ⟨_houtSymEnv, hnames⟩ :=
                                                  seEvalExpr_le_facts md gconf sconf symEnv specs
                                                    s1 s2 exprSpec hexpr
                                                exact hnames badName
                                          · by_cases hop15 : op = BinOp.ge
                                            · subst hop15
                                              cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                                  (Expr.bop BinOp.ge s1 s2) with
                                              | error msg' => rw [hexpr] at heq; simp at heq
                                              | ok exprSpec =>
                                                  simp only [seEvalAssignmentNonConst,
                                                    hexpr] at heq
                                                  injection heq with heq
                                                  subst heq
                                                  obtain ⟨_houtSymEnv, hnames⟩ :=
                                                    seEvalExpr_ge_facts md gconf sconf symEnv
                                                      specs s1 s2 exprSpec hexpr
                                                  exact hnames badName
                                            · cases hexpr : seEvalExpr md gconf sconf symEnv specs
                                                  (Expr.bop op s1 s2) with
                                              | error msg' => rw [hexpr] at heq; simp at heq
                                              | ok exprSpec =>
                                                  simp only [seEvalAssignmentNonConst, hexpr] at heq
                                                  injection heq with heq
                                                  subst heq
                                                  exact (
                                                    seEvalExpr_bitwise_facts md gconf sconf symEnv
                                                      specs op hop1 hop2 hop3 hop4 hop5 hop6 hop7
                                                      hop8 hop9 hop10 hop11 hop12 hop13 hop14
                                                      hop15 s1 s2 exprSpec hexpr).2
                                                    badName
            | uop op s =>
                cases op with
                | neg =>
                    cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.neg s) with
                    | error msg' => rw [hexpr] at heq; simp at heq
                    | ok exprSpec =>
                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                        injection heq with heq
                        subst heq
                        obtain ⟨v, _hresv, _houtSymEnv, hf⟩ :=
                          seEvalExpr_neg_eq md gconf sconf symEnv specs s exprSpec hexpr
                        rw [hf]
                        cases v <;> exact ⟨trivial, trivial⟩
                | bneg =>
                    cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.bneg s) with
                    | error msg' => rw [hexpr] at heq; simp at heq
                    | ok exprSpec =>
                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                        injection heq with heq
                        subst heq
                        obtain ⟨v, fbool, _hresv, hbool, _houtSymEnv, hf⟩ :=
                          seEvalExpr_bneg_eq md gconf sconf symEnv specs s exprSpec hexpr
                        rw [hf]
                        refine ⟨?_,
                          FormulaNamesBelow_bool_ffterm_var gconf sconf sconf.nextVarId fbool
                            hbool badName⟩
                        cases v <;> simp [FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm]
                | not =>
                    cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.uop UnOp.not s) with
                    | error msg' => rw [hexpr] at heq; simp at heq
                    | ok exprSpec =>
                        simp only [seEvalAssignmentNonConst, hexpr] at heq
                        injection heq with heq
                        subst heq
                        exact (
                          seEvalExpr_not_facts md gconf sconf symEnv specs s exprSpec hexpr).2
                          badName
            | id s =>
                cases hexpr : seEvalExpr md gconf sconf symEnv specs (Expr.id s) with
                | error msg' => rw [hexpr] at heq; simp at heq
                | ok exprSpec =>
                    simp only [hexpr] at heq
                    injection heq with heq
                    subst heq
                    obtain ⟨_houtSymEnv, hnames⟩ :=
                      seEvalExpr_id_eq md gconf sconf symEnv specs s exprSpec hexpr
                    exact hnames badName
        | ok spec' =>
            simp only [seEvalAssignment, hconst] at heq
            injection heq with heq
            subst heq
            simp only [seEvalAssignmentConst] at hconst
            cases hev : Corellzk2smt.SymExec.BigStep.evalExpr md gconf sconf symEnv specs id e with
            | error msg => rw [hev] at hconst; simp at hconst
            | ok r =>
                rw [hev] at hconst
                injection hconst with hconst
                subst hconst
                trivial
    | .new_array id size =>
        simp only [seSimpleCmd] at heq
        cases hsize : tryEvalSimpleExprToFFValue symEnv size with
        | error msg => simp [seNewArray, hsize] at heq
        | ok sizeValue =>
            cases hnew : gconf.sym_exec.new_var_array_new with
            | true =>
                simp only [seNewArray, hsize, hnew] at heq
                injection heq with heq
                subst heq
                rw [seNewArray_eqf_eq sconf.nextVarId sizeValue.val]
                exact newArrayEqf_names_below sconf.nextVarId sizeValue.val badName
            | false =>
                simp only [seNewArray, hsize, hnew] at heq
                injection heq with heq
                subst heq
                trivial
    | .read_array out a index =>
        simp only [seSimpleCmd] at heq
        rcases seReadArray_ok md gconf sconf symEnv specs out a index spec heq with hconst | hnc
        case inr =>
            obtain ⟨_, _, _, _, rfl⟩ :=
              seReadArrayNonConstantIdx_ok md gconf sconf symEnv specs out a index spec hnc
            exact readArrayChain_names_below _ _ badName _ _
        case inl =>
            simp only [seReadArrayConstantIdx] at hconst
            cases hidx : tryEvalSimpleExprToFFValue symEnv index with
            | error msg => rw [hidx] at hconst; simp at hconst
            | ok indexValue =>
                rw [hidx] at hconst
                cases hg : symEnv.get? a with
                | none =>
                    simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg]
                      at hconst
                | some symVal =>
                    cases symVal with
                    | simple sv =>
                        simp [Corellzk2smt.SymExec.Basic.getVar,
                          ← Std.TreeMap.get?_eq_getElem?, hg] at hconst
                    | array arr =>
                        by_cases h : indexValue.val < arr.size
                        · simp only [Corellzk2smt.SymExec.Basic.getVar,
                            ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h] at hconst
                          cases hnew : gconf.sym_exec.new_var_array_read with
                          | true =>
                              simp only [hnew] at hconst
                              injection hconst with hconst
                              subst hconst
                              simp [FormulaNamesBelow, TermNamesBelow,
                                simpleSymValToTerm_names_below]
                          | false =>
                              simp only [hnew] at hconst
                              injection hconst with hconst
                              subst hconst
                              trivial
                        · simp [Corellzk2smt.SymExec.Basic.getVar,
                            ← Std.TreeMap.get?_eq_getElem?, hg, dif_neg h] at hconst
    | .write_array a index value =>
        simp only [seSimpleCmd] at heq
        cases hconst : seWriteArrayConstantIdx md gconf sconf symEnv specs a index value with
        | error msg =>
            simp [seWriteArray, hconst, seWriteArrayNonConstantIdx] at heq
        | ok spec' =>
            simp only [seWriteArray, hconst] at heq
            injection heq with heq
            subst heq
            simp only [seWriteArrayConstantIdx] at hconst
            cases hidx : tryEvalSimpleExprToFFValue symEnv index with
            | error msg => rw [hidx] at hconst; simp at hconst
            | ok indexValue =>
                rw [hidx] at hconst
                cases hg : symEnv.get? a with
                | none =>
                    simp [Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg]
                      at hconst
                | some symVal =>
                    cases symVal with
                    | simple sv =>
                        simp [Corellzk2smt.SymExec.Basic.getVar,
                          ← Std.TreeMap.get?_eq_getElem?, hg] at hconst
                    | array arr =>
                        by_cases h : indexValue.val < arr.size
                        · cases hval : resolveSimpleExpr symEnv value with
                          | error msg =>
                              simp [Corellzk2smt.SymExec.Basic.getVar,
                                ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval] at hconst
                          | ok v =>
                              cases hnew : gconf.sym_exec.new_var_array_write with
                              | true =>
                                  simp only [Corellzk2smt.SymExec.Basic.getVar,
                                    ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval,
                                    hnew] at hconst
                                  injection hconst with hconst
                                  subst hconst
                                  simp [FormulaNamesBelow, TermNamesBelow,
                                    simpleSymValToTerm_names_below]
                              | false =>
                                  simp only [Corellzk2smt.SymExec.Basic.getVar,
                                    ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval,
                                    hnew] at hconst
                                  injection hconst with hconst
                                  subst hconst
                                  trivial
                        · simp [Corellzk2smt.SymExec.Basic.getVar,
                            ← Std.TreeMap.get?_eq_getElem?, hg, dif_neg h] at hconst
    | .assert e =>
        simp only [seSimpleCmd, seAssert] at heq
        cases hr : resolveSimpleExpr symEnv e with
        | error msg => simp [hr] at heq
        | ok sv =>
            simp only [hr] at heq
            injection heq with heq
            subst heq
            simp [FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm_names_below]
    | .copy_array out a =>
        simp only [seSimpleCmd] at heq
        cases hg : symEnv.get? a with
        | none =>
            simp [seCopyArray, Corellzk2smt.SymExec.Basic.getVar,
              ← Std.TreeMap.get?_eq_getElem?, hg] at heq
        | some v =>
            simp only [seCopyArray, Corellzk2smt.SymExec.Basic.getVar,
              ← Std.TreeMap.get?_eq_getElem?, hg] at heq
            injection heq with heq
            subst heq
            trivial
    | .if_stmt .. | .loop_exp .. | .loop .. | .func_call .. =>
        simp [seSimpleCmd] at heq

end Corellzk2smt.SymExec.Correctness.SimpleCmdCorrectness
