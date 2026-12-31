import Llzk.Language.Core.Syntax.Printer
import Llzk.Language.Core.Syntax.Parser
import Llzk.Basic
import Llzk.Language.Core.Analysis.Liveness
import Llzk.Language.Core.Analysis.Useless_commands
import Llzk.Language.Core.Analysis.Useless_commands_2iter
import Llzk.FFConstraints.SMT
import Llzk.FFConstraints.Stats
import Llzk.SymExec.BigStep
import Llzk.SymExec.Basic

import Cli

open Llzk.Language.Core.Syntax.Printer
open Llzk.Language.Core.Syntax.Parser
open Llzk.Language.Core.Analysis.Liveness
open Llzk.Language.Core.Analysis.Useless_commands
open Llzk.SymExec.Basic

/-- Experimental "2 iterations" variant of `removeUselessProg`, used only by
    the `-ru2i`/`--removeuseless2iter` flag to compare against the checked
    fixpoint in `removeUselessProg`. -/
def removeUselessProg2iter := @Llzk.Language.Core.Analysis.Useless_commands_2iter.removeUselessProg
open Llzk.SymExec.BigStep
open Llzk.FFConstraints.SMT
open Llzk.FFConstraints.Stats

open Cli


def buildCfg (c : ZKConfig) (p : Parsed) : Except String (SymExecConfig c):= do
  let nextId := 0
  let cmpScm ←
    match p.flag! "comparison_scheme" |>.as! String with
      | "range_of_diff" => pure CmpScm.range_of_diff
      | "normal" => pure CmpScm.normal
      | scm => Except.error s!"Unsupported comparison scheme: {scm}"
  let boolScm ←
    match p.flag! "boolean_scheme" |>.as! String with
      | "range" => pure BoolFFScm.range
      | "mul" => pure BoolFFScm.mul
      | scm => Except.error s!"Unsupported boolean encoding scheme: {scm}"
  let outVarCrit ←
    if p.hasFlag "out_var_crit" then
      match Regex.parse (p.flag! "out_var_crit" |>.as! String) with
      | Except.ok r => pure (some r)
      | Except.error e => Except.error s!"Invalid regular expression for out_var_crit: {e}"
    else
      pure none
  let cfg : SymExecConfig c := {
    nextId := nextId,
    cmpScm := cmpScm,
    ffbool := boolScm,
    out_var_crit := outVarCrit
  }
  Except.ok cfg

def symExec (c : ZKConfig) (p : Parsed) (inFile : String) (outStream : IO.FS.Stream) : IO UInt32 := do
     if p.hasFlag "removeuseless2iter" then
       IO.eprintln s!"Error: -ru2i is only supported with -pp, use -ru for symbolic execution"
       return 1
     IO.println s!"Parsing {inFile}..."
     let initialState ← ParserM.fromFile inFile
     let (prog,_) ← StateT.run (@parseProgram c) initialState
     -- removeUselessProg computes its own liveness information from scratch
     -- (it never reads pre-existing metadata), so calling addLivenessProg
     -- first would be redundant, wasted work when -ru is set.
     let progToExec ←
       if p.hasFlag "removeuseless" then
         IO.println s!"Removing useless commands..."
         pure (removeUselessProg prog)
       else
         IO.println s!"Adding liveness information..."
         pure (addLivenessProg prog)
     IO.println s!"Performing symbolic execution..."
     let mainFunc := p.flag! "main" |>.as! String
     let secfg ← match buildCfg c p with
       | Except.ok cfg => pure cfg
       | Except.error e =>
           IO.eprintln s!"Error building symbolic execution configuration: {e}"
           return 1
     match @seExecProg c secfg progToExec mainFunc with
     | Except.error e =>
         IO.eprintln s!"Error during symbolic execution: {e}"
         return 1
     | Except.ok constraints =>
         -- the main function has no macro if it does not exist or is declared with `func`
         if let Except.error e := Llzk.FFConstraints.Basic.mainFormula constraints then
           IO.eprintln s!"Error: {e}. The main function must be declared with 'def'."
           return 1
         let bytes ← IO.mkRef 0
         let outStream := countingStream outStream bytes
         match p.flag! "smt2_format" |>.as! String with
         | "smtlib" =>
            IO.println s!"Generating encoding using SMT-LIB format..."
            IO.println s!""
            @printConstraintSystem c outStream constraints (p.hasFlag "indent_formula")
            outStream.flush
         | "json" =>
            IO.println s!"Generating encoding using JSON format..."
            IO.println s!""
            @printConstraintSystem_asJSON c outStream constraints
            outStream.flush
         | fmt =>
            IO.eprintln s!"Unsupported SMT output format: {fmt}."
            return 1
         if p.hasFlag "stats" then
           let st := computeStats constraints
           IO.println s!"stats: bytes={← bytes.get} ff_vars={st.ffVars} bool_vars={st.boolVars} \
atoms={st.atoms} term_size={st.size} \
atoms_expanded={st.atomsExpanded} term_size_expanded={st.sizeExpanded}"
         return 0

/- Pretty printing of a given program -/
def prettyPrinting
     (c : ZKConfig) (p : Parsed) (inFile : String) (outStream : IO.FS.Stream)
     : IO Unit := do
     let fc : FormatConfig := {
       indentSize := 2,
       showLiveness := p.hasFlag "showliveness"
     }
     IO.println s!"Parsing {inFile}..."
     let initialState ← ParserM.fromFile inFile
     let (prog,_) ← StateT.run (@parseProgram c) initialState
     -- removeUselessProg computes its own liveness information from scratch
     -- (it never reads pre-existing metadata), so calling addLivenessProg
     -- first would be redundant, wasted work when -ru is set.
     let progToPrint ←
       if p.hasFlag "removeuseless2iter" then
         IO.println s!"Removing useless commands (experimental 2-iterations variant)..."
         pure (removeUselessProg2iter prog)
       else if p.hasFlag "removeuseless" then
         IO.println s!"Removing useless commands..."
         pure (removeUselessProg prog)
       else
         IO.println s!"Adding liveness information..."
         pure (addLivenessProg prog)
     IO.println s!"Pretty printing the input program..."
     IO.println s!""
     printProg fc progToPrint outStream
     outStream.flush


def getZKConfig (p : Parsed) : IO ZKConfig := do
  let zkConfigStr := p.flag! "zkconfig" |>.as! String
  match zkConfigStr with
  | "f7" => return F7
  | "f11" => return F11
  | "g64" => return goldilocks
  | "goldilocks" => return goldilocks
  | "secp256r1" => return secp256r1
  | "secq256r1" => return secp256r1 -- the name used by the Python scripts
  | "pallas" => return pallas
  | "vesta" => return vesta
  | "bn128" => return bn128
  | "grumpkin" => return grumpkin
  | "bls12377" => return bls12377
  | "bls12381" => return bls12381
  | _ => panic! s!"Unsupported ZKConfig: {zkConfigStr}"

/- Main entry point for the command line interface -/
def runLlzkCmd (p : Parsed) : IO UInt32 := do
  let zkConfig ← getZKConfig p
  let input : String := p.positionalArg! "input" |>.as! String
  let outStream ← if p.hasFlag "output" then
    let output : String := p.flag! "output" |>.as! String
    let h ← IO.FS.Handle.mk output IO.FS.Mode.write
    pure (IO.FS.Stream.ofHandle h)
  else
    IO.getStdout
  let code ←
    if p.hasFlag "prettyprint" then
      prettyPrinting zkConfig p input outStream
      pure 0
    else if p.hasFlag "symbolicexec" then
      symExec zkConfig p input outStream
    else
      IO.eprintln "No action specified. Use --help for more information."
      pure 1
  -- don't leave an empty/partial output file behind on failure
  if code != 0 && p.hasFlag "output" then
    try IO.FS.removeFile (p.flag! "output" |>.as! String) catch _ => pure ()
  return code


/- Commandline options -/
def llzkCmd : Cmd := `[Cli|
  llzkCmd VIA runLlzkCmd; ["0.0.1"]
  "Translator for Core Llzk programs."
  FLAGS:
    sl, showliveness;        "Show liveness information for each command."
    ru, removeuseless;       "Remove useless commands from the program."
    ru2i, removeuseless2iter; "Experimental: remove useless commands using a hard-coded \
    2-iterations loop boundary instead of the checked fixpoint (pretty-print only)."
    pp, prettyprint;         "Parse and pretty-print the input program."
    se, symbolicexec;        "Perform symbolic execution of the input program."
    zk, zkconfig : String;   "The ZKConfig to use for symbolic execution (f7,f11,g64,goldilocks, secp256r1 (or secq256r1), pallas, vesta, bn128, grumpkin, bls12377, bls12381). Default is f11."
    m, main : String;        "The main function for symbolic execution (default: main)"
    o, output : String;      "The output file. If not provided, stdout is used."
    smt2, smt2_format : String;  "The format of the SMT output (smtlib,json). Default is smtlib."
    indent, indent_formula;  "Enable indentation when printing formulas (smtlib format only)."
    stats;                   "With -se: print size statistics of the generated formula \
    (bytes, variables, atomic constraints, term size; also with macro calls expanded)."
    cmpscm, comparison_scheme : String; "Encoding of signed comparison (range_of_diff, normal). \
    Default is range_of_diff."
    boolscm, boolean_scheme : String; "Encoding of boolean variables for bits (range, mul). \
    Default is range."
    ovc, out_var_crit : String; "Regular expression used to decide which variables are \
    included in the output. Default is .* (matches everything, i.e. no filtering)."
  ARGS:
    input : String;      "The input program"
  EXTENSIONS:
    defaultValues! #[("zkconfig", "f11"),
                     ("main", "main"),
                     ("smt2_format", "smtlib"),
                     ("comparison_scheme", "range_of_diff"),
                     ("boolean_scheme", "range")
                    ]
]


/-- Main entry point for symbolic execution from command line -/
def main (args : List String) : IO UInt32 := do
  llzkCmd.validate args
