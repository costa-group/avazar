import Llzk.Basic
import Llzk.Language.Core.Semantics.Basic
import Llzk.Language.Core.Semantics.BigStep
import Llzk.SymExec.Basic
import Llzk.SymExec.SymInstr
import Llzk.SymExec.Assignment
import Llzk.FFConstraints.Basic
import Llzk.Language.Core.Syntax.AST
import Llzk.Language.Core.Semantics.BigStep
import Llzk.FFConstraints.Basic
import Llzk.Language.Core.Analysis.DefinedVars


namespace Llzk.SymExec.BigStep

open Llzk.Language.Core.Semantics.Basic
open Llzk.Language.Core.Semantics.BigStep
open Llzk.Language.Core.Syntax.AST
open Llzk.SymExec.Basic
open Llzk.SymExec.SymInstr
open Llzk.Language.Core.Analysis.DefinedVars
open Llzk.FFConstraints.Basic


def addArrayVarInfo {c : ZKConfig}
    (cfg : SymExecConfig c)
    (md : CmdMD)
    (id : VarID)
    (v1 v2 : SymFFArray c)
    (inSymEnv _tbSymEnv _ebSymEnv : SymEnv c)
    (tbF ebF : FFFormula c)
    (symEnv : SymEnv c) -- this is the one for the exit of the if-stmt
    : Except String (IfSpec c) := do
    if (v1.size != v2.size) then
      throw s!"Array size mismatch for variable {id} in then-branch and else-branch"
    else
      let arr : SymFFArray c := (List.replicate v1.size (.const 0)).toArray -- initialize with zeros
      let rec loop
              (idx : Nat)
              (arr : SymFFArray c)
              (nextId : Nat)
              (ffVarSet : FFVarSet)
              (tbF ebF : FFFormula c)
              : Except String (IfSpec c) := do
        if h1: idx < v1.size then
          if h2: idx < v2.size then
            if h3: idx < arr.size then
              let v1AtIdx := v1[idx]'h1
              let v2AtIdx := v2[idx]'h2
              if ( v1AtIdx == v2AtIdx ) then
                let arr' := Array.set arr idx v1AtIdx h3
                loop (idx + 1) arr' nextId ffVarSet tbF ebF
              else
                let v1Term := symVarToTerm v1AtIdx
                let v2Term := symVarToTerm v2AtIdx
                let newId := nextId
                let md' := FFVarMetaData.mk (s!"{id}_{idx}") md.src_info
                let newVar := FFVar.mk newId md'
                let eqTb' : FFFormula c := (.and tbF (.eq (.var newVar) v1Term))
                let eqEb' : FFFormula c := (.and ebF (.eq (.var newVar) v2Term))
                let arr' := Array.set arr idx (.var ⟨newVar,none⟩) h3
                loop (idx + 1) arr' (nextId+1) (ffVarSet.insert newVar)  eqTb' eqEb'
            else
              throw s!"This is not supposed to happen"
          else
            throw s!"This is not supposed to happen"
        else
          let symEnv' := setVar symEnv id (.ffArray arr)
          return {
            inSymEnv := inSymEnv,
            outSymEnv := symEnv',
            tbF := tbF,
            ebF := ebF,
            nextId := nextId,
            newFFVars := ffVarSet,
            newBoolVars := emptyBoolVarSet
          }
      loop 0 arr cfg.nextId emptyFFVarSet tbF ebF

def addFFVarInfo {c : ZKConfig}
    (cfg : SymExecConfig c)
    (md : CmdMD)
    (id : VarID)
    (v1 v2 : SymFFVar c)
    (inSymEnv _tbSymEnv _ebSymEnv : SymEnv c)
    (tbF ebF : FFFormula c)
    (symEnv : SymEnv c) -- this is the one for the exit of the if-stmt
    : Except String (IfSpec c) := do
    let newId := cfg.nextId --  a new
    let md' := FFVarMetaData.mk (s!"{id}") md.src_info
    let newVar := FFVar.mk newId md'
    let symEnv' := setVar symEnv id (.ffVar (.var ⟨newVar, none⟩))
    let v1Term := symVarToTerm v1
    let v2Term := symVarToTerm v2
    let eqTb := .eq (.var newVar) v1Term
    let eqEb := .eq (.var newVar) v2Term
    return {
      inSymEnv := inSymEnv,
      outSymEnv := symEnv',
      tbF := .and tbF eqTb,
      ebF := .and ebF eqEb,
      nextId := cfg.nextId + 1,
      newFFVars := {newVar},
      newBoolVars := emptyBoolVarSet
    }

def addVarInfo {c : ZKConfig}
    (cfg : SymExecConfig c)
    (md : CmdMD)
    (id : VarID)
    (inSymEnv tbSymEnv ebSymEnv : SymEnv c)
    (tbF ebF : FFFormula c)
    (symEnv : SymEnv c) -- this is the one for the exit of the if-stmt
    : Except String (IfSpec c) := do
    if ( !isDefinedVar tbSymEnv id && !isDefinedVar ebSymEnv id ) then
      -- the variable is not defined in either branch, we can ignore it
      return {
        inSymEnv := inSymEnv,
        outSymEnv := symEnv,
        tbF := tbF,
        ebF := ebF,
        nextId := cfg.nextId,
        newFFVars := emptyFFVarSet,
        newBoolVars := emptyBoolVarSet
      }
    else
      let tbVarInfo ← getVar tbSymEnv id -- lookup the variable info in then-branch
      let ebVarInfo ← getVar ebSymEnv id -- lookup the variable info in else-branch
      if (ebVarInfo == tbVarInfo) then
        let symEnv' := setVar symEnv id tbVarInfo
        -- the variable has the same info in both branches, we can keep it as is
        return {
         inSymEnv := inSymEnv,
         outSymEnv := symEnv',
         tbF := tbF,
         ebF := ebF,
         nextId := cfg.nextId,
         newFFVars := emptyFFVarSet,
         newBoolVars := emptyBoolVarSet
        }
      else
        match tbVarInfo, ebVarInfo with
        | .ffVar v1, .ffVar v2 =>
          addFFVarInfo cfg md id v1 v2 inSymEnv tbSymEnv ebSymEnv tbF ebF symEnv
        | .ffArray v1, .ffArray v2 =>
          addArrayVarInfo cfg md id v1 v2 inSymEnv tbSymEnv ebSymEnv tbF ebF symEnv
        | _, _ => throw s!"Type mismatch for variable {id} in then-branch and else-branch"

def mergeIfBranches' {c : ZKConfig}
    (cfg : SymExecConfig c)
    (md : CmdMD)
    (inSymEnv tbSymEnv ebSymEnv : SymEnv c)
    (tbF ebF : FFFormula c)
    (liveVars : List VarID)
    (symEnv : SymEnv c) -- this is the one for the exit of the if-stmt
    : Except String (IfSpec c) := do
    match liveVars with
    | [] =>
        return {
          inSymEnv := inSymEnv,
          outSymEnv := symEnv,
          tbF := tbF,
          ebF := ebF,
          nextId := cfg.nextId,
          newFFVars := emptyFFVarSet,
          newBoolVars := emptyBoolVarSet
        }
    | varId :: rest =>
      -- handle one variable
      let ifSpecP ← addVarInfo cfg md varId inSymEnv tbSymEnv ebSymEnv tbF ebF symEnv
      let cfg' := { cfg with nextId := ifSpecP.nextId }
      -- handle the rest of variables
      let ifSpec' ← mergeIfBranches' cfg' md inSymEnv tbSymEnv ebSymEnv
                                     ifSpecP.tbF ifSpecP.ebF rest ifSpecP.outSymEnv
      return {
        inSymEnv := inSymEnv,
        outSymEnv := ifSpec'.outSymEnv,
        tbF := ifSpec'.tbF,
        ebF := ifSpec'.ebF,
        nextId := ifSpec'.nextId,
        newFFVars := ifSpecP.newFFVars ∪ ifSpec'.newFFVars,
        newBoolVars := ifSpecP.newBoolVars ∪ ifSpec'.newBoolVars
      }

def mergeIfBranches {c : ZKConfig}
    (cfg : SymExecConfig c)
    (md : CmdMD)
    (inSymEnv tbSymEnv ebSymEnv : SymEnv c)
    (tbF ebF : FFFormula c)
    (cond : Cond c)
    : Except String (CmdsSpec c) := do
    let condSpec ← sEvalCond cfg md inSymEnv cond
    let cfg' := { cfg with nextId := condSpec.nextId }
    let vars := match cfg.out_var_crit with
                | some r => inSymEnv.keys
                | none => md.liveness.live_out.toList
    let ifSpec ← mergeIfBranches' cfg' md inSymEnv tbSymEnv ebSymEnv
                                  tbF ebF
                                  --md.liveness.live_out.toList
                                  --inSymEnv.keys
                                  vars
                                  emptySymEnv
    return {
      inSymEnv := ifSpec.inSymEnv,
      outSymEnv := ifSpec.outSymEnv,
      f := .ite (condSpec.f) ifSpec.tbF ifSpec.ebF,
      nextId := ifSpec.nextId,
      newFFVars := condSpec.newFFVars ∪ ifSpec.newFFVars,
      newBoolVars := condSpec.newBoolVars ∪ ifSpec.newBoolVars
    }



def fetchFuncSpec {c : ZKConfig}
  (specs : List (FuncSpec c)) (fname : FName) : Except String (FuncSpec c) :=
  match specs with
  | [] => Except.error s!"Spec for function {fname} not found"
  | spec :: specs' =>
      if spec.name == fname then
        Except.ok spec
      else
        fetchFuncSpec specs' fname

def symValueToMacroParam {c : ZKConfig}
  (acc : List (MacroCallParam c)) (sv : SymValue c)
  : List (MacroCallParam c) :=
  match sv with
  | .ffVar v =>
    match v with
    | .var ffVar => (.var (.inl ffVar.var)) :: acc
    | .const c => (.ff c) :: acc
  | .ffArray arr =>
    arr.toList.foldl (fun acc' elem =>
      match elem with
      | .var ffVar => (.var (.inl ffVar.var)) :: acc'
      | .const c => (.ff c) :: acc'
    ) acc

def simplExpsToMacroParams' {c : ZKConfig}
  (symEnv : SymEnv c) (acc : List (MacroCallParam c)) (exps : List (SimpleExpr c))
  : Except String (List (MacroCallParam c)) := do
  match exps with
  | [] => Except.ok acc
  | exp :: exps' =>
     let accm' ← match exp with
                     | SimpleExpr.var id =>
                       let param ← getVar symEnv id
                       pure (symValueToMacroParam acc param)
                     | SimpleExpr.val c _ => pure ((.ff c)::acc)
     simplExpsToMacroParams' symEnv accm' exps'

def simplExpsToMacroParams {c : ZKConfig}
  (symEnv : SymEnv c) (exps : List (SimpleExpr c)) : Except String (List (MacroCallParam c)) := do
  let ps ← simplExpsToMacroParams' symEnv [] exps
  return ps.reverse

def varsToMacroParams {c : ZKConfig}
  (cfg : SymExecConfig c)
  (md : CmdMD)
  (formalRets : List Param) -- there are the return types
  (actualRets : List VarID) -- there are the return variables in the caller
  (newFFVars : FFVarSet) -- the new finite field variables introduce for return variables
  (symEnv : SymEnv c) -- the symbolic environment in the caller
  (acc : List (MacroCallParam c))
  :
  Except String (RetVarsSpec c) := do
  match formalRets, actualRets with
  | [], [] => Except.ok {
      outSymEnv := symEnv,
      newFFVars := newFFVars,
      nextId := cfg.nextId,
      actRetsVars := acc.reverse
    }
  | (formalRet :: formalRets'), (actualRet :: actualRets') =>
      match formalRet.type with
      | VarType.ff =>
          let newId := cfg.nextId
          let md' := FFVarMetaData.mk actualRet md.src_info
          let newVar := FFVar.mk newId md'
          let symEnv' := setVar symEnv actualRet (.ffVar (.var ⟨newVar, none⟩))
          let newFFVars' := newFFVars.insert newVar
          let cfg' := { cfg with nextId := cfg.nextId + 1 }
          let acc' := (.var (.inl newVar)) :: acc
          varsToMacroParams cfg' md formalRets' actualRets' newFFVars' symEnv' acc'
      | VarType.array size =>
          let newIds := List.range size -- new variable ids for array elements
          let ffVars := newIds.map
                         (fun id => FFVar.mk
                                      (id+cfg.nextId)
                                      (FFVarMetaData.mk s!"{actualRet}_at_{id}" md.src_info))
          let symVals := ffVars.map (fun v => (SymFFVar.var ⟨v, none⟩))
          let newArray := symVals.toArray
          let symEnv' := setVar symEnv actualRet (.ffArray newArray)
          let newFFVars' := ffVars.foldl (fun s var => s.insert var) newFFVars
          let cfg' := { cfg with nextId := cfg.nextId + size }
          let acc' := ffVars.foldl (fun acc var => (.var (.inl var)) :: acc) acc
          varsToMacroParams cfg' md formalRets' actualRets' newFFVars' symEnv' acc'
  | _, _ => Except.error "Mismatch in the number of formal and actual parameters"


def extract_concrete_arg {c : ZKConfig}
    (_cfg : SymExecConfig c)
    (symEnv : SymEnv c)
    (arg : SimpleExpr c)
    : Except String (Value c) := do
  match arg with
  | SimpleExpr.var v => do
      let val ← Llzk.SymExec.Basic.getVar symEnv v
      match val with
      | SymValue.ffVar fv =>
        match fv with
        | SymFFVar.var _ => Except.error "Expected a concrete value"
        | SymFFVar.const value => return (Value.scalar value)
      | SymValue.ffArray arr =>
        let concrete_vals ← arr.toList.mapM (fun v => do
          match v with
          | SymFFVar.var _ => Except.error "Expected a concrete value"
          | SymFFVar.const value => return value
        )
        return (Value.array concrete_vals.toArray)
  | SimpleExpr.val v _=> return (Value.scalar v)

def extract_concrete_args {c : ZKConfig}
    (cfg : SymExecConfig c)
    (symEnv : SymEnv c)
    (args : List (SimpleExpr c))
    : Except String (List (Value c)) := do
    args.mapM (fun arg => extract_concrete_arg cfg symEnv arg)

def seFuncCallConcrete {c : ZKConfig}
    (cfg : SymExecConfig c)
    (globals : GlobalEnv c)
    (md : CmdMD)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (p : List (FuncWithMD c))
    (fname : FName)
    (args : List (SimpleExpr c))
    (outs : List VarID)
    : Except String (CmdsSpec c) := do
    let concrete_args ← extract_concrete_args cfg symEnv args
    let output ← evalFun defSemConfig globals p fname concrete_args
    let sym_out := output.map (fun v => match v with
                                        | Value.scalar s => SymValue.ffVar (SymFFVar.const s)
                                        | Value.array arr => SymValue.ffArray (arr.map (fun s => SymFFVar.const s)))
    let symEnv' ← Llzk.SymExec.Basic.setVars symEnv outs sym_out

    return {
      inSymEnv := symEnv,
      outSymEnv := symEnv',
      f := FFFormula.true,
      nextId := cfg.nextId,
      newFFVars := emptyFFVarSet,
      newBoolVars := emptyBoolVarSet
    }

def seFuncCallSym {c : ZKConfig}
    (cfg : SymExecConfig c)
    (globals : GlobalEnv c)
    (md : CmdMD)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (p : List (FuncWithMD c))
    (fname : FName)
    (args : List (SimpleExpr c))
    (outs : List VarID)
    : Except String (CmdsSpec c) := do
  let spec ← fetchFuncSpec specs fname
  let argParams ← simplExpsToMacroParams symEnv args
  let retVarsSpec ← varsToMacroParams cfg md spec.rets outs emptyFFVarSet symEnv []
  let ffAuxVars := List.range spec.numAuxFFVars
  let ffAuxVarParams : List (MacroCallParam c) :=
      ffAuxVars.map (fun id =>
         (.var (.inl (FFVar.mk
                         (id + retVarsSpec.nextId)
                         (FFVarMetaData.mk s!"{fname}_aux_{id}" md.src_info))))
      )
  let boolAuxVars := List.range spec.numAuxBoolVars
  let boolAuxVarParams : List (MacroCallParam c) :=
      boolAuxVars.map (fun id =>
         (.var (.inr (BoolVar.mk
                        (id + spec.numAuxFFVars + retVarsSpec.nextId)
                        (BoolVarMetaData.mk s!"{fname}_aux_{id}" md.src_info))))
      )
  let params := argParams ++ retVarsSpec.actRetsVars ++ ffAuxVarParams ++ boolAuxVarParams
  return {
    inSymEnv := symEnv,
    outSymEnv := retVarsSpec.outSymEnv,
    f := .call fname params,
    nextId := retVarsSpec.nextId + spec.numAuxFFVars + spec.numAuxBoolVars,
    newFFVars := retVarsSpec.newFFVars ∪ (ffAuxVarParams.foldl (fun s param =>
                      match param with
                      | .var (.inl ffVar) => s.insert ffVar
                      | _ => s) emptyFFVarSet),
    newBoolVars := boolAuxVarParams.foldl (fun s param =>
                      match param with
                      | .var (.inr boolVar) => s.insert boolVar
                      | _ => s) emptyBoolVarSet
  }


def seFuncCall {c : ZKConfig}
    (cfg : SymExecConfig c)
    (globals : GlobalEnv c)
    (md : CmdMD)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (p : List (FuncWithMD c))
    (fname : FName)
    (args : List (SimpleExpr c))
    (outs : List VarID)
    : Except String (CmdsSpec c) := do
    let (func, _) ← Llzk.Language.Core.Syntax.AST.fetchFunc p fname
    match func with
    | .mk fmd _ =>
      if fmd.no_sym_exec then
        seFuncCallConcrete cfg globals md symEnv specs p fname args outs
      else
        seFuncCallSym cfg globals md symEnv specs p fname args outs


def symEnvToMacroVarsInfo {c : ZKConfig} (cfg : SymExecConfig c) (symEnv : SymEnv c) : MacroVarsInfo c :=
  symEnv.toList.foldl (fun acc (id, symVal) =>
    -- Skip bindings whose variable name doesn't match the output criterion.
    let incvars := match cfg.out_var_crit with
                  | some r => r.test id
                  | none => true
    if !incvars then
      acc
    else
    match symVal with
    | .ffVar v =>
      match v with
      | .var ffVar => (id,(MacroVarInfo.ffVar ffVar.var)) :: acc
      | .const c => (id,(MacroVarInfo.const c)) :: acc
    | .ffArray arr =>
      let a := arr.toList.map (fun elem =>
          match elem with
          | .var ffVar => (.inl ffVar.var)
          | .const v => (.inr v)
        )
      (id, MacroVarInfo.array a) :: acc
  ) []


def genCondAnnotation {c : ZKConfig} (cond : Cond c) : String :=
  match cond with
  | .eq s1 s2 => s!"{s1} == {s2}"

def genExprAnnotation {c : ZKConfig} (e : Expr c) : String :=
  match e with
  -- arithmetic
  | .bop op s1 s2 =>
      s!"{op} {s1} {s2}"
  | .uop op s =>
      s!"{op} {s}"
  | .id s =>
      s!"{s}"

def genCmdAnnotation' {c : ZKConfig} (cmd : ComWithMD c) (inSymEnv outSymEnv : SymEnv c) : String :=
  match cmd with
  | .mk _ info =>
      match info with
      | .skip => s!"skip"
      | .assert out => s!"assert {out}"
      | .assign out e => s!"{out} := {genExprAnnotation e}"
      | .if_stmt cond _tb _eb =>
          s!"if ({genCondAnnotation cond})"
      | .loop_exp rep _body => s!"repeat_exp {rep}"
      | .loop _rep _body => panic! "there should be no case for loop with constant repetition"
      | .new_array out size => s!"array.new {size} {out}"
      | .read_array out arr idx => s!"array.read {arr}[{idx}] {out}"
      | .write_array arr idx value => s!"array.write {value} {arr}[{idx}]"
      | .copy_array out arr => s!"array.copy {arr} {out}"
      | .func_call outs fname args =>
         let outsStr := String.intercalate ", " (outs.map (fun v => s!"{v}"))
         let argsStr := String.intercalate ", " (args.map toString)
         if (outs == []) then
            s!"call {fname} ({argsStr})  | no return"
         else
            s!"call {fname} ({argsStr}) to {outsStr}"

def symEnvToMacroVarsInfo' {c : ZKConfig} (symEnv : SymEnv c) (args : List VarID)
  : MacroVarsInfo c :=
  -- keep only vars that are in the argument list
  args.foldl (fun acc id =>
    match getVar symEnv id with
    | Except.ok (.ffVar v) =>
      match v with
      | .var ffVar => (id,(MacroVarInfo.ffVar ffVar.var)) :: acc
      | .const c => (id,(MacroVarInfo.const c)) :: acc
    | Except.ok (.ffArray arr) =>
      let a := arr.toList.map (fun elem =>
          match elem with
          | .var ffVar => (.inl ffVar.var)
          | .const v => (.inr v)
        )
      (id, MacroVarInfo.array a) :: acc
    | Except.error _ => acc -- this should not happen
  ) []

def genVarsInfo {c : ZKConfig} (cmd : ComWithMD c) (inSymEnv outSymEnv : SymEnv c) :
  Option (MacroVarsInfo c × MacroVarsInfo c) :=
  match cmd with
  | .mk _ info =>
      match info with
      | .func_call outs _fname args =>
        let args' := args.foldl (fun acc arg =>
                      match arg with
                      | SimpleExpr.var id => id :: acc
                      | SimpleExpr.val _ _ => acc
                ) []
        some (symEnvToMacroVarsInfo' inSymEnv args', symEnvToMacroVarsInfo' outSymEnv outs)
      | _ => none


def genCmdAnnotation {c : ZKConfig} (cmd : ComWithMD c) (inSymEnv outSymEnv : SymEnv c)
  : FormulaAnnotation c :=
  let metaData := genCmdAnnotation' cmd inSymEnv outSymEnv
  let varsInfo := genVarsInfo cmd inSymEnv outSymEnv
  {
    meta_data := metaData,
    var_info := varsInfo
  }
-- symEnvToMacroVarsInfo senv'

mutual


def seCmd {c : ZKConfig}
    (cfg : SymExecConfig c)
    (globals : GlobalEnv c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c)) (p : List (FuncWithMD c)) (i : ComWithMD c)
    : Except String (CmdsSpec c) := do
  match i with
   | .mk md cmd =>
      match cmd with
      | Com.skip => seSkip cfg md symEnv
      | Com.assert out => seAssert cfg md symEnv out
      | Com.assign id e => seAssignment cfg md symEnv id e
      | Com.new_array id size => seNewArray cfg md symEnv id size
      | Com.read_array out a idx => seArrayRead cfg globals md symEnv out a idx
      | Com.write_array a idx value => seArrayWrite cfg md symEnv a idx value
      | Com.copy_array out a => seArrayCopy cfg globals md symEnv out a
      | Com.if_stmt cond tb eb =>
          match evalCond cfg md symEnv cond with
          | Except.error _e =>
              let tbSpec ← seCmds cfg globals symEnv specs p tb
              let ebSpec ← seCmds cfg globals symEnv specs p eb
              let cfg' := { cfg with nextId := max tbSpec.nextId ebSpec.nextId }
              let ifSpec ← mergeIfBranches
                            cfg' md
                            symEnv tbSpec.outSymEnv ebSpec.outSymEnv tbSpec.f ebSpec.f cond
              return {
                inSymEnv := symEnv,
                outSymEnv := ifSpec.outSymEnv,
                f := ifSpec.f,
                nextId := ifSpec.nextId,
                newFFVars := ifSpec.newFFVars ∪ tbSpec.newFFVars ∪ ebSpec.newFFVars,
                newBoolVars := ifSpec.newBoolVars ∪ tbSpec.newBoolVars ∪ ebSpec.newBoolVars
              }
          | Except.ok condVal =>
              if condVal then
                let tb ← seCmds cfg globals symEnv specs p tb
                return {
                  inSymEnv := tb.inSymEnv,
                  outSymEnv := tb.outSymEnv,
                  f := tb.f,
                  nextId := tb.nextId,
                  newFFVars := tb.newFFVars,
                  newBoolVars := tb.newBoolVars
                  }
              else
                let eb ← seCmds cfg globals symEnv specs p eb
                return {
                  inSymEnv := eb.inSymEnv,
                  outSymEnv := eb.outSymEnv,
                  f := eb.f,
                  nextId := eb.nextId,
                  newFFVars := eb.newFFVars,
                  newBoolVars := eb.newBoolVars
                }
      | Com.loop_exp repExp body =>
          let rep ← simpleExprToFF symEnv repExp
          let loop := (ComWithMD.mk md (Com.loop rep.val body))
          seCmd cfg globals symEnv specs p loop
      | Com.loop (rep+1) body =>
          let specFirstIter ← seCmds cfg globals symEnv specs p body -- first iteration
          let cfg' := { cfg with nextId := specFirstIter.nextId }
          let specRestIter ←
                seCmd cfg' globals specFirstIter.outSymEnv specs p (ComWithMD.mk md (Com.loop rep body))
          return {
            inSymEnv := symEnv,
            outSymEnv := specRestIter.outSymEnv,
            f := .and specFirstIter.f specRestIter.f,
            nextId := specRestIter.nextId,
            newFFVars := specFirstIter.newFFVars ∪ specRestIter.newFFVars,
            newBoolVars := specFirstIter.newBoolVars ∪ specRestIter.newBoolVars
          }
      | Com.loop 0 _body =>
          return {
            inSymEnv := symEnv,
            outSymEnv := symEnv,
            f := .true,
            nextId := cfg.nextId,
            newFFVars := emptyFFVarSet,
            newBoolVars := emptyBoolVarSet
          }

      | Com.func_call outs fname args =>
          seFuncCall cfg globals md symEnv specs p fname args outs
termination_by (numOfLoopExpCom i, sizeOfCom i)
decreasing_by
    -- recursive call with then-branch, when the condition is not known
    · have h1 : numOfLoopExpComs tb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- recursive call with else-branch, when the condition is not known
    · have h1 : numOfLoopExpComs eb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- recursive call with then-branch, when the condition is known
    · have h1 : numOfLoopExpComs tb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- recursive call with else-branch, when the condition is known
    · have h1 : numOfLoopExpComs eb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- the case of loop_exp
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.left
      grind
    -- the 1st iteration of loop
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.right
      simp only [sizeOfCom]
      grind
    -- the rest of iterations of loop
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.right
      simp only [sizeOfCom]
      grind


def seCmds {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (symEnv : SymEnv c) (specs : List (FuncSpec c)) (p : List (FuncWithMD c)) (cmds : List (ComWithMD c))
  : Except String (CmdsSpec c) := do
  match cmds with
  | [] => return {
      inSymEnv := symEnv,
      outSymEnv := symEnv,
      f := .true,
      nextId := cfg.nextId,
      newFFVars := emptyFFVarSet,
      newBoolVars := emptyBoolVarSet
  }
  | cmd :: rest => do
    let cmdSpec ← seCmd cfg globals symEnv specs p cmd
    let cfg' := { cfg with nextId := cmdSpec.nextId }
    let cmdsSpec ← seCmds cfg' globals cmdSpec.outSymEnv specs p rest
    return {
      inSymEnv := symEnv,
      outSymEnv := cmdsSpec.outSymEnv,
      --f := .and cmdSpec.f cmdsSpec.f
      f := .and (.anno cmdSpec.f (genCmdAnnotation cmd symEnv cmdSpec.outSymEnv))
                cmdsSpec.f,
      nextId := cmdsSpec.nextId,
      newFFVars := cmdSpec.newFFVars ∪ cmdsSpec.newFFVars,
      newBoolVars := cmdSpec.newBoolVars ∪ cmdsSpec.newBoolVars
    }
termination_by (numOfLoopExpComs cmds, sizeOfComs cmds)
decreasing_by
  -- recursive call on cmd
  · have h1 : numOfLoopExpCom cmd ≤ numOfLoopExpCom cmd + numOfLoopExpComs rest := by
      grind
    rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
    · apply Prod.Lex.left
      simp only [numOfLoopExpComs]
      exact h_less
    · simp only [numOfLoopExpComs]
      rw [← h_equal]
      apply Prod.Lex.right
      simp only [sizeOfComs]
      grind
  -- recursive call on rest
  · have h1 : numOfLoopExpComs rest ≤ numOfLoopExpCom cmd + numOfLoopExpComs rest := by
      grind
    rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
    · apply Prod.Lex.left
      simp only [numOfLoopExpComs]
      exact h_less
    · simp only [numOfLoopExpComs]
      rw [← h_equal]
      apply Prod.Lex.right
      simp only [sizeOfComs]
      grind


end


def genInitialSymEnv {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c) (md : FuncMD) (f : Func c) (args : List Param)
  : Except String (Nat × List FFVar × SymEnv c) := do
--  let symEnv := emptySymEnv
  let symEnv : SymEnv c :=
    -- Every variable used in the function starts as the constant 0, as in the
    -- concrete semantics (`evalFun` in `Language/Core/Semantics/BigStep.lean`).
    (usedVariablesOfFunc globals.contains f).foldl
      (fun env id => setVar env id (SymValue.ffVar (SymFFVar.const 0))) emptySymEnv
  let rec loop (symEnv : SymEnv c) (args : List Param) (nextId : Nat) (acc : List FFVar)
    : Except String (Nat × List FFVar × SymEnv c) :=
    match args with
    | [] => Except.ok (nextId, acc.reverse, symEnv)
    | arg :: args' =>
        match arg.type with
        | VarType.ff =>
            let md := FFVarMetaData.mk s!"{arg.name}" md.src_info
            let newVar := FFVar.mk nextId md
            let symEnv' := setVar symEnv arg.name (.ffVar (.var ⟨newVar,none⟩))
            loop symEnv' args' (nextId + 1) (newVar :: acc)
        | VarType.array size =>
            let newIds := List.range size -- new variable ids for array elements
            let ffVars := newIds.map
                         (fun id => FFVar.mk
                                      (id+nextId)
                                      (FFVarMetaData.mk s!"{arg.name}_at_{id}" md.src_info))
            let symVals := ffVars.map (fun v => (SymFFVar.var ⟨v,none⟩))
            let newArray := symVals.toArray
            let symEnv' := setVar symEnv arg.name (.ffArray newArray)
            let accm' := ffVars.foldl (fun acc var => var :: acc) acc
            loop symEnv' args' (nextId + size) accm'
  loop symEnv args 0 []


def genSymEnvWithRetsBinding {c : ZKConfig}
    (cfg : SymExecConfig c) (md : FuncMD)
    (rets : List Param)
    (bodySpecOutSymEnv : SymEnv c)
    (bodySpecF : FFFormula c)
    : Except String (Nat × (List FFVar) × (SymEnv c) × (FFFormula c)) :=
  let rec loop
      (rets : List Param) (nextId : Nat) (senv : SymEnv c)
      (acc : List FFVar) (bodySpecF : FFFormula c)
    : Except String (Nat × (List FFVar) × (SymEnv c) × (FFFormula c)) := do
      match rets with
    | [] => Except.ok (nextId, acc.reverse, senv, bodySpecF)
    | ret :: rets' =>
        let symVal ← getVar bodySpecOutSymEnv ret.name
        match symVal with
        | .ffVar v =>
          let t := symVarToTerm v
          let ffVar := FFVar.mk nextId (FFVarMetaData.mk s!"ret_{ret.name}" md.src_info)
          let f := .eq (FFTerm.var ffVar) t
          let senv' := setVar senv ret.name (.ffVar (.var ⟨ffVar, symVarToBinRep v⟩))
          loop rets' (nextId + 1) senv' (ffVar :: acc) (.and bodySpecF f)
        | .ffArray arr =>
          let ts := arr.toList
          let (_,nextId',acc',bodySpecF',newArrayAsList) :=
              ts.foldl (fun (s : Nat × Nat × List FFVar × FFFormula c × List (SymFFVar c))
                       (v : SymFFVar c) =>
                  let (idx, nextId, acc, f, arr) := s
                  let ffVar := FFVar.mk
                                 nextId
                                 (FFVarMetaData.mk s!"ret_{ret.name}_at_{idx}" md.src_info)
                  let t := symVarToTerm v
                  let bs := symVarToBinRep v
                  let sv := SymFFVar.var ⟨ffVar, bs⟩
                  let eq := .eq (FFTerm.var ffVar) t
                  (idx + 1, nextId + 1, ffVar :: acc, .and f eq, sv::arr))
                (0, nextId, acc, bodySpecF, [])
          let senv' := setVar senv ret.name (.ffArray newArrayAsList.reverse.toArray)
          loop rets' nextId' senv' acc' bodySpecF'
  loop rets cfg.nextId bodySpecOutSymEnv [] bodySpecF

def genRetsBinding {c : ZKConfig}
    (cfg : SymExecConfig c) (md : FuncMD)
    (rets : List Param)
    (bodySpecOutSymEnv : SymEnv c)
    (bodySpecF : FFFormula c)
    : Except String (Nat × (List FFVar) × (FFFormula c)) :=
  let rec loop (rets : List Param) (nextId : Nat) (acc : List FFVar) (bodySpecF : FFFormula c)
    : Except String (Nat × (List FFVar) × (FFFormula c)) := do
    match rets with
    | [] => Except.ok (nextId, acc.reverse, bodySpecF)
    | ret :: rets' =>
        let symVal ← getVar bodySpecOutSymEnv ret.name
        match symVal with
        | .ffVar v =>
          let t := symVarToTerm v
          let ffVar := FFVar.mk nextId (FFVarMetaData.mk s!"ret_{ret.name}" md.src_info)
          let f := .eq (FFTerm.var ffVar) t
          loop rets' (nextId + 1) (ffVar :: acc) (.and bodySpecF f)
        | .ffArray arr =>
          let ts := arr.toList
          let (_,nextId',acc',bodySpecF') :=
              ts.foldl (fun (s : Nat × Nat × List FFVar × FFFormula c) (v : SymFFVar c) =>
                  let (idx, nextId, acc, f) := s
                  let t := symVarToTerm v
                  let ffVar := FFVar.mk
                                 nextId
                                 (FFVarMetaData.mk s!"ret_{ret.name}_at_{idx}" md.src_info)
                  let eq := .eq (FFTerm.var ffVar) t
                  (idx + 1, nextId + 1, ffVar :: acc, .and f eq))
                (0, nextId, acc, bodySpecF)
          loop rets' nextId' acc' bodySpecF'
  loop rets cfg.nextId [] bodySpecF


def seExecFunc {c : ZKConfig}
    (cfg : SymExecConfig c) (globals : GlobalEnv c) (md : FuncMD)
    (f : Func c) (specs : List (FuncSpec c)) (p : List (FuncWithMD c))
    : Except String (FuncSpec c) := do
  match f with
  | .mk name params rets body =>
    let (nextId, inVars, symEnv) ← genInitialSymEnv cfg globals md f params
    let cfg' := { cfg with nextId := nextId }
    let bodySpec ← seCmds cfg' globals symEnv specs p body
    let cfg'' := { cfg' with nextId := bodySpec.nextId }
--    let (nextId, retVars, bodySpecF) ← genRetsBinding cfg'' md rets bodySpec.outSymEnv bodySpec.f
    let (nextId, retVars, senv', bodySpecF) ←
       genSymEnvWithRetsBinding cfg'' md rets bodySpec.outSymEnv bodySpec.f
    let boolAuxVars : List Var := bodySpec.newBoolVars.toList.map (fun v => .inr v)
    let ffAuxVars : List Var := bodySpec.newFFVars.toList.map (fun v => .inl v)
    let auxVars := ffAuxVars ++ boolAuxVars
    let allVars := inVars.map (.inl ·) ++ retVars.map (.inl ·) ++ auxVars
    return {
      name := name,
      inSymEnv := symEnv,
      outSymEnv := senv',
      params := params,
      rets := rets,
      f := { name := name,
             params := allVars,
             body := bodySpecF,
             vars_info := symEnvToMacroVarsInfo cfg senv'
          },
      nextId := nextId,
      numAuxFFVars := ffAuxVars.length,
      numAuxBoolVars := boolAuxVars.length,
      }


def seExecFuncs {c : ZKConfig}
    (cfg : SymExecConfig c) (globals : GlobalEnv c) (p : List (FuncWithMD c)) :=
  let rec loop (funcs : List (FuncWithMD c)) (specs : List (FuncSpec c)) (p' : List (FuncWithMD c))
    : Except String (List (FuncSpec c)) := do
    match funcs with
    | [] => Except.ok specs
    | funcWmd :: funcs' =>
        match funcWmd with
        | .mk md func =>
          if md.no_sym_exec then
            loop funcs' specs (funcWmd::p')
          else
            let spec ← seExecFunc cfg globals md func specs p'
            loop funcs' (spec :: specs) (funcWmd::p')
  loop p.reverse [] []

def seExecProg {c : ZKConfig}
    (cfg : SymExecConfig c)
    (p : ProgWithMD c)
    (mainFuncName : FName)
    : Except String (FFConstraintSystem c) := do
    match p with
    | .mk _ funcs =>
    let globals := globalsTpGlobalsEnv funcs.globals
    let funcSpecs ← seExecFuncs cfg globals funcs.functions
    let macros := funcSpecs.map (fun spec => spec.f)
    return {
      macros := macros,
      main := mainFuncName
    }

end Llzk.SymExec.BigStep
