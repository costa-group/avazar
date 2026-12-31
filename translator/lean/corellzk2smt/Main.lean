import Corellzk2smt.Language.Core.Syntax.Printer
import Corellzk2smt.Language.Core.Syntax.Parser
import Corellzk2smt.Basic
import Corellzk2smt.Config
import Corellzk2smt.Language.Core.Analysis.Liveness
import Corellzk2smt.Language.Core.Analysis.Useless_commands
import Corellzk2smt.Language.Core.Analysis.Useless_commands_2iter
import Corellzk2smt.FFConstraints.SMT
import Corellzk2smt.FFConstraints.Stats
import Corellzk2smt.SymExec.BigStep
import Cli
import Regex

open Corellzk2smt.Language.Core.Syntax.Printer
open Corellzk2smt.Language.Core.Syntax.Parser
open Corellzk2smt.Language.Core.Analysis.Liveness (addLivenessProg)
open Corellzk2smt.Language.Core.Analysis.Useless_commands
open Corellzk2smt.Config
open Corellzk2smt.FFConstraints.SMT
open Corellzk2smt.FFConstraints.Stats
open Corellzk2smt.SymExec.BigStep

open Cli

/-- Experimental "2 iterations" variant of `removeUselessProg`, used only by
    the `-ru2i`/`--removeuseless2iter` flag to compare against the checked
    fixpoint in `removeUselessProg`. -/
def removeUselessProg2iter :=
  @Corellzk2smt.Language.Core.Analysis.Useless_commands_2iter.removeUselessProg

/- Build the ZKConfig depending on the choosen prime -/
def buildZKConfig (p : Parsed) : IO ZKConfig := do
  let zkConfigStr := p.flag! "zkconfig" |>.as! String
  match zkConfigStr with
  | "f5" => return F5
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

/- Build the GlobalConfig configuration that we will pass everywhere -/
def buildGlobalConfig (c : ZKConfig) (_p : Parsed) : IO (GlobalConfig c) := do
  let gconf : GlobalConfig c := default
  let outVarCrit : String → Bool ←
    if _p.hasFlag "out_var_crit" then
      match Regex.parse (_p.flag! "out_var_crit" |>.as! String) with
      | Except.ok r => pure (fun id => r.test id)
      | Except.error e =>
        throw <| IO.userError s!"Invalid regular expression for out_var_crit: {e}"
    else
      pure (fun _ => true)
  let boolScm ←
    match _p.flag! "boolean_scheme" |>.as! String with
      | "range" => pure BoolFFVarScm.range
      | "mul" => pure BoolFFVarScm.mul
      | scm => throw <| IO.userError s!"Unsupported boolean encoding scheme: {scm}"
  pure { gconf with
    prog_printer.show_liveness := _p.hasFlag "showliveness",
    sym_exec.boolFFVarScm := boolScm,
    out_var_crit := outVarCrit }

/- Pretty printing of a given program -/
def prettyPrinting
  (c : ZKConfig) (gconf : GlobalConfig c)
  (_p : Parsed) (inFile : String) (outStream : IO.FS.Stream)
     : IO Unit := do
     IO.println s!"Parsing {inFile}..."
     let initialState ← ParserM.fromFile gconf inFile
     let (prog,_) ← StateT.run (@parseProg c) initialState
     -- removeUselessProg computes its own liveness information from scratch
     -- (it never reads pre-existing metadata), so calling addLivenessProg
     -- first would be redundant, wasted work when -ru is set.
     let progToPrint ←
       if _p.hasFlag "removeuseless2iter" then
         IO.println s!"Removing useless commands (experimental 2-iterations variant)..."
         pure (removeUselessProg2iter prog)
       else if _p.hasFlag "removeuseless" then
         IO.println s!"Removing useless commands..."
         pure (removeUselessProg prog)
       else
         IO.println s!"Adding liveness information..."
         pure (addLivenessProg prog)
     IO.println s!"Pretty printing the input program..."
     IO.println s!""
     printProg gconf progToPrint outStream
     outStream.flush


/- Symbolic execution -/
def symExec (c : ZKConfig) (gconf : GlobalConfig c) (p : Parsed) (inFile : String) (outStream : IO.FS.Stream) : IO UInt32 := do
     if p.hasFlag "removeuseless2iter" then
       IO.eprintln s!"Error: -ru2i is only supported with -pp, use -ru for symbolic execution"
       return 1
     IO.println s!"Parsing {inFile}..."
     let initialState ← ParserM.fromFile gconf inFile
     let (prog,_) ← StateT.run (@parseProg c) initialState
     -- symbolic execution does not use liveness information, so there is no need to
     -- compute it when -ru is not set.
     let progToExec ←
       if p.hasFlag "removeuseless" then
         IO.println s!"Removing useless commands..."
         pure (removeUselessProg prog)
       else
         pure prog
     IO.println s!"Performing symbolic execution..."
     let mainFunc := p.flag! "main" |>.as! String
     match @seExecProg c gconf progToExec mainFunc with
     | Except.error e =>
         IO.eprintln s!"Error during symbolic execution: {e}"
         return 1
     | Except.ok constraints =>
         -- the main function has no macro if it does not exist or is declared with `func`
         if let Except.error e := Corellzk2smt.FFConstraints.Basic.mainFormula gconf constraints then
           IO.eprintln s!"Error: {e}. The main function must be declared with 'def'."
           return 1
         let bytes ← IO.mkRef 0
         let outStream := countingStream outStream bytes
         match p.flag! "smt2_format" |>.as! String with
         | "smtlib" =>
            IO.println s!"Generating encoding using SMT-LIB format..."
            IO.println s!""
            @printConstraintSystem c gconf outStream constraints (p.hasFlag "indent_formula")
            outStream.flush
         | "json" =>
            IO.println s!"Generating encoding using JSON format..."
            IO.println s!""
            @printConstraintSystem_asJSON c gconf outStream constraints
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



/- Main entry point for the command line interface -/
def corellzk2smtRunner (p : Parsed) : IO UInt32 := do
  --
  -- Build the ZKConfig
  let zkConfig ← buildZKConfig p
  --
  -- Build the GlobalConfig
  let gconf ← buildGlobalConfig zkConfig p
  --
  -- We have to have an input file
  let input : String := p.positionalArg! "input" |>.as! String
  --
  -- Output wither goes to a file, or to the standard output if not output file is specified
  let outStream ← if p.hasFlag "output" then
    let output : String := p.flag! "output" |>.as! String
    let h ← IO.FS.Handle.mk output IO.FS.Mode.write
    pure (IO.FS.Stream.ofHandle h)
  else
    IO.getStdout
  --
  -- Now we can do the action specified by the user
  let code ←
    if p.hasFlag "prettyprint" then
      prettyPrinting zkConfig gconf p input outStream
      pure 0
    else if p.hasFlag "symbolicexec" then
      symExec zkConfig gconf p input outStream
    else
      IO.eprintln "No action specified. Use --help for more information."
      pure 1
  -- don't leave an empty/partial output file behind on failure
  if code != 0 && p.hasFlag "output" then
    try IO.FS.removeFile (p.flag! "output" |>.as! String) catch _ => pure ()
  return code


/- Commandline options -/
def corellzk2smtCli : Cmd := `[Cli|
  corellzk2smtCli VIA corellzk2smtRunner; ["0.0.1"]
  "Translator for Core Llzk programs."
  FLAGS:
    sl, showliveness;        "With -pp: show liveness information for each command."
    ru, removeuseless;       "Remove useless commands from the program."
    ru2i, removeuseless2iter; "Experimental: remove useless commands using a hard-coded \
    2-iterations loop boundary instead of the checked fixpoint (pretty-print only)."
    pp, prettyprint;         "Parse and pretty print the input program."
    se, symbolicexec;        "Perform symbolic execution of the input program."
    zk, zkconfig : String;   "The ZKConfig to use for symbolic execution (f5, f7, f11, g64, \
    goldilocks, secp256r1 (or secq256r1), pallas, vesta, bn128, grumpkin, bls12377, bls12381). Default is f11."
    m, main : String;        "The main function for symbolic execution (default: main)"
    o, output : String;      "The output file. If not provided, the standard output is used."
    smt2, smt2_format : String;  "The format of the SMT output (smtlib,json). Default is smtlib."
    indent, indent_formula;  "Enable indentation when printing formulas (smtlib format only)."
    stats;                   "With -se: print size statistics of the generated formula \
    (bytes, variables, atomic constraints, term size; also with macro calls expanded)."
    boolscm, boolean_scheme : String; "Encoding of boolean variables for bits (range, mul). \
    Default is range."
    ovc, out_var_crit : String; "Regular expression used to decide which variables are included in \
    the vars_info of each macro (JSON format). By default all variables are included."
  ARGS:
    input : String;      "The input program"
  EXTENSIONS:
    defaultValues! #[("zkconfig", "f11"),
                     ("main", "main"),
                     ("smt2_format", "smtlib"),
                     ("boolean_scheme", "range")
                    ]
]


/-- Main entry point for symbolic execution from command line -/
def main (args : List String) : IO UInt32 := do
  corellzk2smtCli.validate args
