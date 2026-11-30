import BeautiProof.Report
import BeautiProof.Suggest
import Std.Data.HashMap

/-! `beautiproof --help` -/

open Lean Elab Meta BeautiProof

def usage : String := "usage: beautiproof <file.lean> [mode] [--toolbox \"rfl | omega | simp_all\"]

modes
  (none)            one line per step: role, line:col, tactic, reasons
  --json            the same as JSON
  --grade           per theorem: hidden decisions (the measure) and visible ones, and where
                    decisions hide: buried cases (with the lemmas their proof term uses),
                    unnamed hypotheses, holes. exit 0 = every proof is a block proof,
                    1 = something hidden, 2 = Lean errors, 3 = the file is untrusted (kernel
                    replay fails, a library tactic redefined), 4 = toolchain mismatch,
                    5 = --only names no theorem of the file
                    --only a,b grades the named theorems and the file's own lemmas they use;
                    --given c,d leaves out lemmas the course hands out
  --html out.html   block report (+ out.html.json summary)
  --editor out.html block editor for every `sorry` (+ out.html.json)
  --sigs            statements, definitions and axioms (for checking a rewrite).
                    exit 2 = Lean errors, 3 = sorry or a new axiom

--lemma-rule open: a lemma written in a step that splits into cases need only serve the cases
  the toolbox cannot close (default: every case of the step; see design doc §4 and §7).
--toolbox replaces what counts as needing no thought (default:
  rfl | decide | assumption | contradiction | omega | simp_all, plus one inversion).
Files in another Lake project: LEAN_PATH=<project>/.lake/build/lib/lean, same Lean version."

def statementOf (r : FileResult) (n : Name) : IO String := do
  let some c := r.env.find? n | return "?"
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let (s, _) ← (MetaM.run' (toLatex c.type)).toIO ctx { env := r.env }
  return s

/-- The editor page, read at run time (`.lake/build/bin/beautiproof` → `editor/editor.html`). -/
def editorTemplate : IO String := do
  let exe ← IO.appPath
  let root := ((exe.parent.bind (·.parent)).bind (·.parent)).bind (·.parent)
  IO.FS.readFile ((root.getD ".") / "editor" / "editor.html")

/-- Theorem header text from its first line up to the `sorry`. -/
def headerBefore (src : String) (line col : Nat) : String := Id.run do
  let lines := (src.splitOn "\n").toArray
  let mut start := line - 1
  for _ in [0:200] do
    let l := (lines[start]?.getD "").trimAscii.toString
    if l.startsWith "theorem" || l.startsWith "lemma" || l.startsWith "example" || start == 0 then break
    start := start - 1
  let body := (lines.extract start (line - 1)).toList
  let last := String.ofList ((lines[line - 1]?.getD "").toList.take col)
  let last := last.trimAsciiEnd.toString
  return "\n".intercalate (if last.trimAscii.isEmpty then body else body ++ [last])

def sourceOf (r : FileResult) (steps : Array Step) : String := Id.run do
  let lines := r.fileMap.source.splitOn "\n"
  let some first := steps[0]? | return ""
  let last := steps.foldl (fun m s => max m s.line) first.line
  return "\n".intercalate ((lines.drop (first.line - 2)).take (last - first.line + 2))

/-- Declarations Lean generates (equation lemmas, recursors, `_proof_` helpers). -/
def isAux (n : Name) : Bool :=
  n.isInternal || n.components.any fun c =>
    let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "proof_" ||
    ["below", "brecOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "sizeOf_spec",
     "induct", "injEq", "inj", "ctorIdx", "ctorElim", "ctorElimType", "elim", "eq_def", "eq_unfold",
     "fun_cases", "mutual_induct", "binductionOn", "ibelow"].contains s

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Why the analysis of this file cannot be trusted, read from what Lean built, not the text:
    the kernel must accept every constant of the file again (so `debug.skipKernelTC`, however
    spelled, and meta code that assigns proofs are caught), and the file must not attach its own
    macro or elaborator to syntax the library declares (`macro_rules` on `decide`, `@[macro …]`). Notation the file declares for itself is its own business. -/
def untrustedReasons (r : FileResult) : IO (List String) := do
  let mut out := []
  let mine : Std.HashMap Name ConstantInfo := r.env.constants.map₂.foldl (init := {}) fun m n c => m.insert n c
  try let _ ← r.headerEnv.replay mine
  catch e =>
    let msg := " ".intercalate ((toString e).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· != ""))
    out := out ++ [s!"the kernel rejects this file: {msg.take 200}"]
  let proj : Std.HashSet Name := (projectConsts r.env).foldl (init := {}) fun acc (n, _) => acc.insert n
  let own (k : Name) := proj.contains k
  -- the tables also hold what the imports registered: keep the entries this file added
  let local_ (d : Name) := r.env.constants.map₂.contains d
  let entries : List (String × List (Name × Name)) := [
    ("macro", (macroAttribute.ext.getState r.env).newEntries.map fun e => (e.key, e.declName)),
    ("tactic elaborator", (Lean.Elab.Tactic.tacticElabAttribute.ext.getState r.env).newEntries.map fun e => (e.key, e.declName)),
    ("term elaborator", (Lean.Elab.Term.termElabAttribute.ext.getState r.env).newEntries.map fun e => (e.key, e.declName))]
  -- a library tactic keyword that the file gives a syntax of its own (`syntax "omega" : tactic`)
  let cat := (Parser.parserExtension.getState r.env).categories.find? `tactic
  let cat0 := (Parser.parserExtension.getState r.headerEnv).categories.find? `tactic
  if let (some c, some c0) := (cat, cat0) then
    let t0 : Std.TreeMap Name (List (Parser.Parser × Nat)) Name.quickCmp := c0.tables.leadingTable
    let t1 : Std.TreeMap Name (List (Parser.Parser × Nat)) Name.quickCmp := c.tables.leadingTable
    for (tk, ps) in t1.toList do
      let n0 := ((t0.get? tk).map (·.length)).getD 0
      if n0 > 0 && ps.length > n0 then
        out := out ++ [s!"the file gives the tactic keyword `{tk}` a syntax of its own"]
    -- the same for tokens that come after a tactic (`<;>`)
    let u0 : Std.TreeMap Name (List (Parser.Parser × Nat)) Name.quickCmp := c0.tables.trailingTable
    let u1 : Std.TreeMap Name (List (Parser.Parser × Nat)) Name.quickCmp := c.tables.trailingTable
    for (tk, ps) in u1.toList do
      let n0 := ((u0.get? tk).map (·.length)).getD 0
      if n0 > 0 && ps.length > n0 then
        out := out ++ [s!"the file gives the tactic token `{tk}` a syntax of its own"]
  -- extension points Lean documents for `macro_rules` (`decreasing_trivial`, `get_elem_tactic`…)
  let extensible (k : Name) : Bool :=
    let s := k.toString
    (s.splitOn "ecreasing_").length > 1 || (s.splitOn "et_elem").length > 1 || (s.splitOn "rray_get_dec").length > 1 ||
      (s.splitOn "rray_mem_dec").length > 1
  -- term notation (`xs[i]` in a course template) does not change what a tactic does
  let tacticCat := (Parser.parserExtension.getState r.headerEnv).categories.find? `tactic
  let isTacticKind (k : Name) : Bool := ((tacticCat.map (·.kinds.contains k)).getD false) || k == ``Lean.Parser.Term.byTactic
  for (what, es) in entries do
    for (k, d) in es do
      if local_ d && !own k && !extensible k && ((what != "term elaborator" && what != "macro") || isTacticKind k) then
        let why := s!"a {what} of this file redefines `{k}`"
        if !out.contains why then out := out ++ [why]
  return out

/-- The source text of a declaration. -/
def declSource (r : FileResult) (n : Name) : IO String := do
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let (x, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env := r.env }
  match x with
  | some rg =>
    let lines := (r.fileMap.source.splitOn "\n").toArray
    return "\n".intercalate ((lines.extract (rg.range.pos.line - 1) rg.range.endPos.line).toList)
  | none => return ""

/-- Does the elaborated declaration spell out cases as a recursor (or a local alias of one)?
    Read from what Lean resolved inside the declaration, so comments play no part. -/
def termRecursor (r : FileResult) (res : Array (String.Pos.Raw × Name)) (d : Name) : IO Bool := do
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let (x, _) ← (findDeclarationRanges? d : CoreM _).toIO ctx { env := r.env }
  match x with
  | some rg =>
    -- the proof starts at the first `:=` outside brackets after the name: the statement may
    -- mention a function defined by recursion, the proof is what spells cases or not
    let a0 := r.fileMap.ofPosition rg.selectionRange.endPos
    let b := r.fileMap.ofPosition rg.range.endPos
    let src := r.fileMap.source
    let mut depth : Int := 0
    let mut a := a0
    let mut i := a0
    let mut prev := ' '
    while i < b do
      let ch := String.Pos.Raw.get src i
      if ch == '(' || ch == '[' || ch == '{' || ch == '⟨' then depth := depth + 1
      if ch == ')' || ch == ']' || ch == '}' || ch == '⟩' then depth := depth - 1
      if depth == 0 && prev == ':' && ch == '=' then a := i; break
      prev := ch
      i := String.Pos.Raw.next src i
    return res.any fun (p, c) => a ≤ p && p ≤ b && recursorLike r.env c
  | none => return false

/-- Does the text spell out cases as a recursor term (`xs.rec`, `Nat.recOn`, `@Even.rec`…)? -/
def spellsRecursor (txt : String) : Bool :=
  let toks := (String.ofList (txt.toList.map fun c =>
    if c.isAlphanum || c == '_' || c == '.' || c == '\'' then c else ' ')).splitOn " "
  toks.any fun t => [".rec", ".recOn", ".casesOn", ".brecOn", ".recAux"].any (t.endsWith ·) || t == "rec"

/-- `example`s written as terms leave no steps and no constant: find them in the source. -/
def termExamples (src : String) : List (Nat × Bool) := Id.run do
  let lines := (src.splitOn "\n").toArray
  let mut out := []
  for h : i in [0:lines.size] do
    let l := lines[i]
    if l.startsWith "example" then
      -- the text from `:=` on, up to the next blank line
      let mut j := i
      let mut txt := ""
      while j < lines.size && (j == i || (lines[j]?.getD "").trimAscii.toString != "") do
        txt := txt ++ " " ++ (lines[j]?.getD ""); j := j + 1
      let after := (txt.splitOn ":=").drop 1 |> " ".intercalate |>.trimAscii.toString
      if !after.startsWith "by" then out := out ++ [(i + 1, spellsRecursor after)]
  return out

/-- A declaration the user wrote: it has a source range (generated helpers do not). -/
def isUserDecl (r : FileResult) (n : Name) : IO Bool := do
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let (x, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env := r.env }
  return x.isSome && !(isAuxRecursor r.env n) && !(isNoConfusion r.env n)

/-- The name a grader sees: the full name (`Aexp.evalR_iff_eval`), without the private prefix. -/
def displayName (d : Name) : String := ((privateToUserName? d).getD d).toString

/-- `--only` and `--given` match a full name or its last parts (`evalR_iff_eval`, `Aexp.evalR_iff_eval`). -/
def nameMatches (o : String) (d : Name) : Bool :=
  let s := displayName d
  s == o || s.endsWith ("." ++ o)

/-- The proofs of this file: theorems, and `def`s whose type is a proposition. -/
def proofDecls (r : FileResult) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let mut out := #[]
  for (n, c) in r.env.constants.map₂.toList do
    let isProof ← match c with
      | .thmInfo _ => pure true
      | .defnInfo d => do
        let (b, _) ← (MetaM.run' (do return (!(← isInstance n)) && (← isProp d.type))).toIO ctx { env := r.env }
        pure b
      | _ => pure false
    if isProof then
      if ← isUserDecl r n then out := out.push n
  return out

def axiomsOf (r : FileResult) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
  let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env := r.env }
  return ax.qsort Name.lt

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then IO.println usage; return 0
  let some path := args.head? | IO.println usage; return 1
  -- options
  let rec dropOpt : List String → List String
    | "--toolbox" :: _ :: rest => dropOpt rest
    | "--only" :: _ :: rest => dropOpt rest
    | "--given" :: _ :: rest => dropOpt rest
    | "--lemma-rule" :: _ :: rest => dropOpt rest
    | a :: rest => a :: dropOpt rest
    | [] => []
  if ((args.dropWhile (· != "--lemma-rule")).drop 1 |>.head?) == some "open" then lemmaRuleOpen.set true
  match (args.dropWhile (· != "--toolbox")).drop 1 |>.head? with
  | some tb => toolboxOverride.set (some ((tb.splitOn "|").map (·.trimAscii.toString) |>.filter (· != "")))
  | none => pure ()
  let mode := (dropOpt args).drop 1
  -- `--only a,b`: grade only the named theorems (the exercises, not the lemmas a course hands out)
  let listOpt (flag : String) : List String := match (args.dropWhile (· != flag)).drop 1 |>.head? with
    | some l => (l.splitOn ",").map (·.trimAscii.toString) |>.filter (· != "")
    | none => []
  let only := listOpt "--only"
  -- `--given a,b`: lemmas the course hands out; everything else a named theorem uses is graded
  let given := listOpt "--given"
  -- the core library on the search path must be the one this analyzer was built with
  let leanV ← (try (do
      let o ← IO.Process.output { cmd := "lean", args := #["--version"] }
      pure o.stdout) catch _ => pure "")
  if leanV != "" && (leanV.splitOn s!"version {Lean.versionString}").length == 1 then
    IO.eprintln s!"toolchain mismatch: analyzer built with Lean {Lean.versionString}, but `lean` here is: {leanV.trimAscii}"
    IO.eprintln "run from a directory whose lean-toolchain matches, or build the analyzer with the project's version"
    return 4
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let r ← elabFile path
  let errs := r.messages.toList.filter (·.severity == .error)
  for m in errs do IO.eprintln s!"lean error {m.pos.line}:{m.pos.column}: {← m.data.toString}"
  let errCode : UInt32 := if errs.isEmpty then 0 else 2
  let mine := projectConsts r.env
  match mode with
  | ["--sigs"] =>
    -- what a proof rewrite must not change: statements, definitions, axioms (sorry is an axiom)
    let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
    let pp (e : Expr) : IO String := do
      let (s, _) ← (MetaM.run' (do return toString (← ppExpr e))).toIO ctx { env := r.env }
      return s.replace "\n" " "
    -- sorry anywhere (also in generated helpers, also in `example`s) fails the check
    let mut bad := false
    for m in r.messages.toList do
      if m.severity == .warning && ((← m.data.toString).splitOn "declaration uses 'sorry'").length > 1 then
        bad := true
    for (n, c) in r.env.constants.map₂.toList do
      if c matches .thmInfo _ then
        if (← axiomsOf r n).any (!standardAxioms.contains ·) then bad := true
      if c matches .axiomInfo _ then bad := true
      if !(← isUserDecl r n) then continue
      match c with
      | .thmInfo _ =>
        let ax := (← axiomsOf r n).filter (!standardAxioms.contains ·)
        IO.println s!"thm\t{n}\t{← pp c.type}\t#{c.type.hash}\taxioms={ax.toList}"
      | .defnInfo d =>
        -- a recursive definition keeps its body in helpers (`n.match_1`, `n.eq_1`, …): hash them too
        let helpers := r.env.constants.map₂.toList.filter fun (m, _) => m.getPrefix == n
        let h := helpers.foldl (init := d.value.hash) fun acc (_, hc) =>
          mixHash acc (mixHash hc.type.hash ((hc.value?.map (·.hash)).getD 0))
        IO.println s!"def\t{n}\t{← pp c.type}\t#{c.type.hash}\tvalue#{h}"
      | .inductInfo ii =>
        IO.println s!"ind\t{n}\t{← pp c.type}\t#{c.type.hash}"
        for k in ii.ctors do
          if let some kc := r.env.find? k then IO.println s!"ctor\t{k}\t{← pp kc.type}\t#{kc.type.hash}"
      | .axiomInfo _ => IO.println s!"axiom\t{n}\t{← pp c.type}"
      | _ => pure ()
    for why in ← untrustedReasons r do
      IO.println s!"untrusted\t{why}"; bad := true
    return (if errCode != 0 then errCode else if bad then 3 else 0)
  | ["--editor", out] =>
    let thms := mine.filterMap fun (n, c) => if c matches .thmInfo _ then some n else none
    let defs := mine.filterMap fun (n, c) => if c matches .defnInfo _ then some n else none
    let mut items := #[]
    let mut toolboxReady := false
    for (ci, ti) in tacticInfos r.trees do
      if ti.stx.getKind != ``Lean.Parser.Tactic.tacticSorry || !(isOriginal ti.stx) then continue
      let some g := ti.goalsBefore.head? | continue
      let decl := ci.parentDecl?.getD .anonymous
      let pos := r.fileMap.toPosition (ti.stx.getPos?.getD 0)
      let budget ← IO.mkRef 120
      let selfType := (r.env.find? decl).map (·.type)
      -- the exercise's original (same statement) and every lemma proved from it, up to 3 steps
      let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
      let originals ← match selfType with
        | some st => do
          let (os, _) ← (MetaM.run' (thms.filterM fun l => do
              if l == decl then return false
              let some c := (← getEnv).find? l | return false
              withoutModifyingState (isDefEq c.type st))).toIO ctx { env := r.env }
          pure os
        | none => pure []
      let usesOf (l : Name) : List Name :=
        (((r.env.find? l).bind (·.value? (allowOpaque := true))).map (·.getUsedConstants.toList)).getD []
      let mut forbidden := originals
      for _ in [0:3] do
        forbidden := forbidden ++ (thms.filter fun l => !forbidden.contains l && (usesOf l).any forbidden.contains)
      -- imported proofs are not loaded, so also forbid what comes after an original in its module
      let lineOf (n : Name) : IO (Option Nat) := do
        let (x, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env := r.env }
        return x.map (·.range.pos.line)
      for o in originals do
        let some ol ← lineOf o | continue
        for l in thms do
          if forbidden.contains l || r.env.getModuleIdxFor? l != r.env.getModuleIdxFor? o then continue
          if let some ll ← lineOf l then
            if ll > ol then forbidden := forbidden ++ [l]
      let cx : SCtx := { thms, defs, self := decl, budget, selfType, forbidden }
      if !toolboxReady then
        let _ ← initToolbox r
        toolboxReady := true
      let node ← ({ ci with mctx := ti.mctxBefore }).runMetaM {}
        (withCurrHeartbeats <| Term.TermElabM.run' (Term.withoutErrToSorry (explore cx g 6 "" "")))
      items := items.push (Json.mkObj [
        ("name", toJson (shortName decl)), ("statement", toJson (← statementOf r decl)),
        ("line", toJson pos.line), ("col", toJson pos.column),
        ("header", toJson (headerBefore r.fileMap.source pos.line pos.column)), ("root", node)])
    let data := Json.mkObj [("file", toJson path), ("theorems", Json.arr items)]
    IO.FS.writeFile (out ++ ".json") data.compress
    IO.FS.writeFile out ((← editorTemplate).replace "/*DATA*/" data.compress)
    IO.println s!"wrote {out} ({items.size} open goal(s))"
    return errCode
  | _ => pure ()
  let steps ← analyze r
  let res := resolvedConsts r
  match mode with
  | ["--json"] => IO.println (jsonReport steps).pretty; return errCode
  | ["--grade"] =>
    -- every theorem of this file (by source range), every `example`, also term proofs
    -- a `def` whose type is a proposition is a proof too
    let mut decls : Array Name ← proofDecls r
    for st in steps do
      if !decls.contains st.decl then decls := decls.push st.decl
    if !only.isEmpty then
      let missing := only.filter fun o => !(decls.any (nameMatches o ·))
      if !missing.isEmpty then
        IO.eprintln s!"--only: no theorem named {missing} in {path}"
        return 5
      -- the named theorems and every proof of this file they use (the student's helpers)
      let mut keep : Array Name := decls.filter fun d => only.any (nameMatches · d)
      for _ in [0:8] do
        for d in keep do
          let uses := (((r.env.find? d).bind (·.value? (allowOpaque := true))).map (·.getUsedConstants)).getD #[]
          for u in uses do
            if decls.contains u && !keep.contains u && !given.any (nameMatches · u) then keep := keep.push u
      decls := keep
    let mut items := #[]
    let mut needsWork := false
    for d in decls.qsort Name.lt do
      let ss := steps.filter (·.decl == d)
      -- a hole is any axiom beyond the standard three: `sorry`, `native_decide`, `decide +native`
      let holeAxioms ← if r.env.contains d then pure ((← axiomsOf r d).filter (!standardAxioms.contains ·)) else pure #[]
      let sorried := !holeAxioms.isEmpty
      let at_ (st : Step) := Json.mkObj [("line", toJson st.line), ("col", toJson st.col), ("tactic", toJson st.src)]
      let leaps0 := ss.filter (·.leap) |>.map fun st =>
        Json.mkObj [("line", toJson st.line), ("col", toJson st.col), ("tactic", toJson st.src),
                    ("hiddenCases", Json.arr (st.hidden.toArray.map fun (c, us) =>
                      Json.mkObj [("case", toJson c), ("uses", toJson us)]))]
      let unnamed := ss.filter (·.unnamed) |>.map at_
      let holes := ss.filter (·.hole) |>.map at_
      -- a term proof is one block; it hides the cases only when it spells them as a recursor term
      -- a recursor written in the term parts of the proof (outside every step; `exact` steps are
      -- judged as steps)
      let inSteps (p : String.Pos.Raw) := ss.any fun st => st.p0 ≤ p.byteIdx && p.byteIdx ≤ st.p1
      let termRec ← termRecursor r (res.filter fun (p, _) => !inSteps p) d
      -- a term proof that spells its cases as a recursor: say so, with the line
      let declLine ← do
        let ctx : Core.Context := { fileName := "", fileMap := r.fileMap }
        let (x, _) ← (findDeclarationRanges? d : CoreM _).toIO ctx { env := r.env }
        pure ((x.map (·.range.pos.line)).getD 0)
      let leaps := if termRec then leaps0.push (Json.mkObj [("line", toJson declLine), ("col", toJson 0),
          ("tactic", toJson "term proof"), ("hiddenCases", Json.arr #[Json.mkObj [("case", toJson "—"),
            ("uses", toJson ["recursor term"])]])]) else leaps0
      let extra := (if sorried && holes.isEmpty then 1 else 0) + (if termRec then 1 else 0)
      let dist := blockDistance ss extra
      let verdict := if dist == 0 then "block proof" else "needs work"
      if verdict != "block proof" then needsWork := true
      items := items.push (Json.mkObj [
        ("theorem", toJson (displayName d)), ("line", toJson declLine),
        ("verdict", toJson verdict),
        ("steps", toJson ss.size),
        ("visibleDecisions", toJson (visibleDecisions ss)),
        ("hiddenDecisions", toJson dist),
        ("routine", toJson (ss.filter (fun st => st.role == .mech && !st.hole)).size),
        ("termProof", toJson ss.isEmpty),
        ("extraRoutineLines", toJson (ss.filter (·.extraRoutine)).size),
        ("hiddenLeaps", Json.arr leaps), ("unnamedHypotheses", Json.arr unnamed),
        ("holes", Json.arr holes), ("usesSorry", toJson sorried),
        ("axioms", toJson (holeAxioms.toList.map toString)),
        -- second axis: already a block proof, but could read shorter (does not change the verdict)
        ("polishHints", Json.arr ((polishHints ss).toArray.map fun (l, c) =>
          Json.mkObj [("line", toJson l), ("suggest", toJson c)]))])
    for (l, rec) in (if only.isEmpty then termExamples r.fileMap.source else []) do
      if rec then needsWork := true
      -- the same fields as every theorem, so a grading script can read them all alike
      items := items.push (Json.mkObj [("theorem", toJson s!"example@{l}"),
        ("verdict", toJson (if rec then "needs work" else "block proof")), ("steps", toJson 0),
        ("visibleDecisions", toJson 0), ("hiddenDecisions", toJson (if rec then 1 else 0)), ("routine", toJson 0),
        ("termProof", toJson true), ("extraRoutineLines", toJson 0),
        ("hiddenLeaps", Json.arr (if rec then #[Json.mkObj [("line", toJson l), ("col", toJson 0), ("tactic", toJson "term proof"),
          ("hiddenCases", Json.arr #[Json.mkObj [("case", toJson "—"), ("uses", toJson ["recursor term"])]])]] else #[])),
        ("unnamedHypotheses", Json.arr #[]), ("holes", Json.arr #[]), ("usesSorry", toJson false),
        ("axioms", Json.arr #[]), ("polishHints", Json.arr #[])])
    let untrusted ← untrustedReasons r
    if !untrusted.isEmpty then needsWork := true
    IO.println (Json.mkObj [("file", toJson path), ("leanErrors", toJson errs.length),
                            ("untrusted", toJson untrusted), ("theorems", Json.arr items)]).pretty
    -- untrusted is its own answer: a grader must not read a forged proof as a matter of style
    return (if errCode != 0 then errCode else if !untrusted.isEmpty then 3 else if needsWork then 1 else 0)
  | ["--html", out] =>
    let decls := steps.foldl (init := #[]) fun acc s => if acc.contains s.decl then acc else acc.push s.decl
    let cx : Ctx := {
      thms := mine.filterMap fun (n, c) => if c matches .thmInfo _ then some n.toString else none
      defs := mine.filterMap fun (n, c) => if c matches .thmInfo _ then none else some n.toString }
    let mut sections := []
    let mut shapes : Std.HashMap String Name := {}
    for d in decls do
      let ss := steps.filter (·.decl == d)
      let stmt ← statementOf r d
      let stmt := if stmt == "?" then ((ss[0]?.map (·.goalBefore)).getD "?") else stmt
      let shape := shapeOf ss ++ s!"|dist{blockDistance ss}"
      let sameAs := if ss.size ≥ 4 then shapes.get? shape else none
      if sameAs.isNone then shapes := shapes.insert shape d
      let sorried ← if r.env.contains d then pure ((← axiomsOf r d).any (!standardAxioms.contains ·)) else pure false
      let extra := if sorried && !(ss.any (·.hole)) then 1 else 0
      sections := sections ++ [theoremSection cx d stmt ss (sourceOf r ss) sameAs extra]
    for n in ← proofDecls r do
      if !decls.contains n then
        let bad := (← axiomsOf r n).any (!standardAxioms.contains ·)
        sections := sections ++ [termSection n (← statementOf r n) (bad || (← termRecursor r res n))]
    IO.FS.writeFile out (htmlReport path sections)
    let count (r : Role) := (steps.filter (·.role == r)).size
    IO.FS.writeFile (out ++ ".json") (Json.mkObj [
      ("file", toJson path), ("theorems", toJson decls.size), ("steps", toJson steps.size),
      ("decide", toJson (count .decision)), ("frame", toJson (count .frame)), ("mech", toJson (count .mech)),
      ("hiddenLeaps", toJson (steps.filter (·.leap)).size),
      ("blockProofs", toJson (decls.filter fun d => blockDistance (steps.filter (·.decl == d)) == 0).size),
      ("hiddenDecisions", toJson (blockDistance steps)),
      ("obtainHints", toJson ((String.join sections).splitOn "💡").length.pred)]).pretty
    IO.println s!"wrote {out}"
    return errCode
  | _ => IO.print (textReport steps); return errCode
