import BeautiProof.Flow
import Std.Data.HashMap

/-! Output: plain text (for the smoke gate), JSON, and a folding HTML report. -/

open Lean

namespace BeautiProof

def textReport (steps : Array Step) : String := Id.run do
  let mut s := ""
  for st in steps do
    s := s ++ s!"{st.role.tag}\t{st.line}:{st.col}\t{st.src}\n"
    for w in st.why do s := s ++ s!"\twhy\t{w}\n"
  return s

def jsonReport (steps : Array Step) : Json :=
  Json.arr <| steps.map fun st => Json.mkObj [
    ("decl", toJson st.decl.toString), ("line", toJson st.line), ("col", toJson st.col),
    ("src", toJson st.src), ("role", toJson st.role.tag), ("why", toJson st.why),
    ("goalBefore", toJson st.goalBefore), ("goalsAfter", toJson st.goalsAfter)]

def htmlEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    acc ++ match c with
    | '<' => "&lt;" | '>' => "&gt;" | '&' => "&amp;" | '"' => "&quot;" | c => c.toString

/-- `code` spans in explanations. -/
def codeSpans (s : String) : String := Id.run do
  let parts := ((htmlEscape s).splitOn "`").toArray
  let mut out := ""
  for h : i in [0:parts.size] do
    out := out ++ (if i % 2 == 1 then s!"<code>{parts[i]}</code>" else parts[i])
  return out

def mathInline (tex : String) : String := s!"<span class=\"m\">\\({htmlEscape tex}\\)</span>"

def stepLine (st : Step) : String :=
  let after := if st.goalsAfter.isEmpty then "<span class=\"done\">closed</span>"
    else " ; ".intercalate (st.goalsAfter.map mathInline)
  s!"<div class=\"step {st.role.tag}\"><code>{htmlEscape st.src}</code>" ++
  s!"<div class=\"arrow\">{mathInline st.goalBefore} <span class=\"to\">⟶</span> {after}</div>" ++
  String.join (st.why.map fun w => s!"<div class=\"why\">why: {codeSpans w}</div>") ++ "</div>"

def css : String := "
body{font:15px/1.55 system-ui,sans-serif;max-width:52rem;margin:2rem auto;padding:0 1rem;color:#1d1d1f}
h1{font-size:1.1rem;color:#555;font-weight:500}
section{margin:1.6rem 0} h2{font-size:1rem;margin:0 0 .3rem}
.stmt{overflow-x:auto} ol{margin:.4rem 0 .2rem;padding-left:1.4rem}
.proof{margin:.5rem 0 .2rem}
.blk{position:relative;width:fit-content;max-width:100%;overflow-x:auto;padding:.35rem .75rem;border:1px solid;border-radius:7px;margin-top:-1px}
.blk::before{content:\"\";position:absolute;top:-1px;left:16px;width:18px;height:5px;background:#fff;border:1px solid;border-color:inherit;border-top:none;border-radius:0 0 5px 5px}
.blk.logic,.cblk.logic{background:#ffe8c7;border-color:#e0901a} .blk.defn,.cblk.defn{background:#dde9ff;border-color:#4a86e8}
.blk.lemma,.cblk.lemma{background:#efe2ff;border-color:#8e5bd9} .blk.bg,.cblk.bg{background:#dcf3dc;border-color:#43a843}
.blk.hyp,.cblk.hyp{background:#f1f1f1;border-color:#9a9a9a}
.blk.DECIDE{border-width:2px;font-weight:600} .blk.DECIDE::after{content:\" ●\";color:#ea580c}
.cblk{width:fit-content;max-width:100%;border:1px solid;border-radius:7px;margin-top:-1px}
.legend{font-size:.82em;color:#555;margin:.2rem 0 1rem} .chip{display:inline-block;width:.8em;height:.8em;border-radius:2px;border:1px solid;margin:0 .25rem 0 .7rem;vertical-align:-1px}
.chip.logic{background:#ffe8c7;border-color:#e0901a} .chip.defn{background:#dde9ff;border-color:#4a86e8} .chip.lemma{background:#efe2ff;border-color:#8e5bd9}
.chip.bg{background:#dcf3dc;border-color:#43a843} .chip.hyp{background:#f1f1f1;border-color:#9a9a9a}
.cblk>.blk{border:none;background:none} .cblk>.blk::before{display:none}
.cslot{margin-left:1.3rem;padding:.35rem .4rem .35rem .5rem;background:#fff;border-radius:6px 0 0 6px}
.cfoot{height:.55rem}
details.case{margin:.15rem 0} details.case>summary{list-style:none;cursor:pointer;width:fit-content;max-width:100%;overflow-x:auto;padding:.3rem .7rem;background:#fff4e0;border:1px dashed #e0901a;border-radius:7px}
details.case>summary::before{content:\"▸ \";color:#e0901a} details.case[open]>summary::before{content:\"▾ \"}
details.same>summary{background:#f5f5f5;border-color:#bbb;color:#555}
details.side>summary{background:#f6efff;border-color:#8e5bd9}
.warn{margin-left:.5rem;font-size:.82em;color:#b91c1c;font-weight:600} .ln{margin-left:.5rem;font-size:.75em;color:#aaa}
.verdict{font-size:.8em;margin-left:.5rem;padding:0 .4rem;border-radius:4px} .verdict.ok{background:#dcf3dc;color:#166534} .verdict.bad{background:#fde2e2;color:#991b1b}
.more{color:#888;border-bottom:1px dotted #aaa;cursor:help}
.hint{margin-left:.6rem;font-size:.85em;background:#fff8c5;border:1px solid #e5c100;border-radius:4px;padding:0 .35rem;font-weight:400}
.why{color:#7a5a2a;font-size:.86em;margin-left:.5rem} .given{color:#555;font-size:.9em;margin:.1rem 0 .3rem}
details.src{margin-top:.4rem}
.none{color:#15803d;font-size:.9em}
details{margin:.2rem 0;font-size:.9em} summary{cursor:pointer;color:#888}
.step{margin:.3rem 0 .3rem .5rem;padding-left:.6rem;border-left:3px solid #ddd}
.step.DECIDE{border-color:#fb923c} .arrow{overflow-x:auto;color:#444}
pre{font-size:.85em;background:#f6f6f6;padding:.6rem;overflow-x:auto}
"

/-! ## Proof tree (Curry–Howard): goals are nodes, steps are edges.
A straight run of steps is shown together; a split into several goals folds. -/

def transparent (st : Step) : Bool :=
  match words st.src with
  | w :: _ => w == "case" || w == "next" || w == "·" || w == "case'"
  | [] => true

def contains (a b : Step) : Bool := a.p0 ≤ b.p0 && b.p1 ≤ a.p1 && (a.p0, a.p1) != (b.p0, b.p1)

structure Tree where
  stepOf : Std.HashMap String Step
  nested : Std.HashMap String (List String)   -- step goal id → goals opened inside its syntax

def buildTree (ss : Array Step) : Tree := Id.run do
  let real := ss.filter (!transparent ·)
  let mut stepOf : Std.HashMap String Step := {}
  for st in real do
    if !stepOf.contains st.gid then stepOf := stepOf.insert st.gid st
  for st in real do
    if st.aliasOf != "" && !stepOf.contains st.aliasOf then stepOf := stepOf.insert st.aliasOf st
  let produced := ss.foldl (init := ([] : List String)) fun acc st => acc ++ st.fresh
  let root := (real[0]?.map (·.gid)).getD ""
  let mut nested : Std.HashMap String (List String) := {}
  for t in real do
    if t.gid == root || produced.contains t.gid || t.aliasOf != "" then continue
    if (stepOf.get? t.gid).map (fun u => (u.p0, u.p1) != (t.p0, t.p1)) == some true then continue
    -- innermost enclosing step on another goal
    let encl := real.filter fun a => a.gid != t.gid && contains a t
    if let some a := encl.foldl (init := none) (fun best a =>
        match best with
        | some b => if a.p1 - a.p0 < b.p1 - b.p0 then some a else some b
        | none => some a) then
      let cur := (nested.get? a.gid).getD []
      if !cur.contains t.gid then nested := nested.insert a.gid (cur ++ [t.gid])
  return { stepOf, nested }

def m (tex : String) : String := mathInline tex

def newHyps (st : Step) : List Hyp :=
  st.hypsAfter.filter fun h => !st.hypsBefore.contains h

def hypList (hs : List Hyp) : String :=
  ", ".intercalate (hs.map fun (n, t, isP) =>
    if isP then s!"{m (texName n.toName "mathit")} : {m t}" else m (texName n.toName "mathit"))

def givenList (hs : List Hyp) : String :=
  let props := hs.filter (·.2.2)
  let shown := props.take 3
  let rest := props.drop 3
  hypList shown ++ (if rest.isEmpty then "" else
    s!" <span class=\"more\" title=\"{htmlEscape (", ".intercalate (rest.map (·.1)))}\">+{rest.length}</span>")

def lemmaName (s : String) : String :=
  let cs := (s.splitOn ".").filter (· != "")
  let short := if cs.length ≥ 2 then ".".intercalate (cs.drop (cs.length - 2)) else s
  m s!"\\mathsf\{{texEscape short}}"

def afterGoals (st : Step) : String :=
  if st.goalsAfter.isEmpty then "" else " and ".intercalate (st.goalsAfter.map m)

/-- The step as a sentence of a written proof. -/
def phrase (st : Step) : String :=
  let ws := words st.src
  let arg := (ws.drop 1).head?.getD ""
  let routineTail := if (st.src.splitOn "<;>").length > 1 then
      (if st.leap then ", then automation closes every case" else ", then every case is routine") else ""
  let body := match ws.head? with
  | some "intro" | some "intros" | some "rintro" =>
    let hs := newHyps st
    if hs.isEmpty then "Introduce the assumptions" else s!"Assume {hypList hs}"
  | some "induction" =>
    if st.why.any (·.startsWith "induct on the derivation") then s!"Induction on the derivation {m (texName arg.toName "mathit")}"
    else s!"Induction on {m (texName arg.toName "mathit")}" ++
      (match (ws.dropWhile (· != "generalizing")).drop 1 |>.head? with
       | some v => s!", for every {m (texName v.toName "mathit")}" | none => "")
  | some "cases" | some "rcases" | some "obtain" =>
    if st.role == .frame then s!"Unpack: {hypList (newHyps st)}"
    else if st.why.any (·.startsWith "invert") then s!"Which rule derived {m (texName arg.toName "mathit")}?"
    else s!"Case analysis on {m (texName arg.toName "mathit")}"
  | some "exists" | some "use" | some "refine" | some "refine'" =>
    if st.witness != "" then s!"Take {m st.witness}" ++ (if st.goalsAfter.isEmpty then "" else s!"; show {afterGoals st}")
    else s!"Choose the witness; it remains to show {afterGoals st}"
  | some "apply" | some "exact" =>
    if st.witness != "" then s!"Take {m st.witness}" ++ (if st.goalsAfter.isEmpty then "" else s!"; show {afterGoals st}")
    else if arg == "Or.inl" then s!"Prove the left side: {afterGoals st}"
    else if arg == "Or.inr" then s!"Prove the right side: {afterGoals st}"
    else if ws.head? == some "exact" then s!"By {lemmaName arg}"
    else if st.goalsAfter.isEmpty then s!"By {lemmaName arg}" else s!"By {lemmaName arg}, it suffices to show {afterGoals st}"
  | some "rw" | some "rewrite" =>
    let lem := (((st.src.splitOn "[").getD 1 "").takeWhile (· != ']')).toString
    s!"Rewrite with {", ".intercalate ((lem.splitOn ",").map (lemmaName ·.trimAscii.toString))}" ++
      (if st.goalsAfter.isEmpty then "" else s!": {afterGoals st}")
  | some "simp" =>
    let lem := ((((st.src.splitOn "[").getD 1 "").takeWhile (· != ']')).toString).trimAscii.toString
    let names := (lem.splitOn ",").map (·.trimAscii.toString) |>.filter (· != "")
    let withs := if names.isEmpty then "" else s!" with {", ".intercalate (names.map lemmaName)}"
    if st.goalsAfter.isEmpty then s!"Simplify{withs}" else s!"Simplify{withs}: {afterGoals st}"
  | some "sorry" | some "admit" => "Hole: nothing proved here"
  | some "have" =>
    match newHyps st with
    | [] => "Claim"
    | hs => s!"Claim {hypList hs}"
  | some "show" => s!"Show {afterGoals st}"
  | some "generalize" =>
    match newHyps st with
    | [] => "Generalize"
    | hs => s!"Generalize: {hypList (hs.filter (·.2.2))}"
  | some "subst" => s!"Substitute {m (texName arg.toName "mathit")}"
  | some "constructor" => "Prove each part"
  | some "left" => s!"Prove the left side: {afterGoals st}"
  | some "right" => s!"Prove the right side: {afterGoals st}"
  | some "exfalso" => "Derive a contradiction"
  | some "unfold" => s!"Unfold {lemmaName arg}: {afterGoals st}"
  | some "contradiction" => "Contradiction"
  | _ => s!"<code>{htmlEscape st.src}</code>"
  body ++ routineTail

/-- What kind of knowledge a block uses: the block's colour. -/
inductive Cat | logic | defn | lemma | background | hyp
  deriving BEq

def Cat.cls : Cat → String
  | .logic => "logic" | .defn => "defn" | .lemma => "lemma" | .background => "bg" | .hyp => "hyp"

structure Ctx where
  thms : List String   -- theorems of this file
  defs : List String   -- definitions, inductive types and constructors of this file

def nameIs (full short : String) : Bool := full == short || full.endsWith ("." ++ short)

def catOf (cx : Ctx) (st : Step) : Cat :=
  let ws := words st.src
  let arg := match ws with
    | ("rw" :: _) | ("rewrite" :: _) | ("simp" :: _) =>
      ((((st.src.splitOn "[").getD 1 "").takeWhile (fun c => c != ']' && c != ',')).toString).trimAscii.toString
    | _ => (ws.drop 1).head?.getD ""
  let arg := if arg.startsWith "←" then (arg.drop 1).toString.trimAscii.toString else arg
  let kind :=
    if st.hypsBefore.any (·.1 == arg) then some Cat.hyp
    else if cx.thms.any (nameIs · arg) then some .lemma
    else if cx.defs.any (nameIs · arg) then some .defn
    else if arg != "" && (arg.get 0).isUpper then some .background
    else none
  let logicConsts := ["Exists.intro", "And.intro", "Or.inl", "Or.inr", "Iff.intro", "True.intro", "absurd", "False.elim"]
  match ws.head? with
  | some "apply" | some "exact" =>
    if logicConsts.contains arg then .logic else kind.getD .background
  | some "rw" | some "rewrite" => kind.getD .background
  | some "simp" => kind.getD .background
  | some "unfold" | some "show" | some "dsimp" => .defn
  | some "have" => .lemma
  | _ => .logic

def findingsOf (st : Step) : String :=
  (if st.leap then
    let parts := st.hidden.map fun (c, us) =>
      (if c == "—" then "" else s!"case {c}: ") ++ (if us.isEmpty then "?" else ", ".intercalate us)
    s!"<span class=\"warn\" title=\"a decision is buried in automation; what the buried case uses, read off its proof term\">⚠ hidden · {htmlEscape ("; ".intercalate parts)}</span>" else "") ++
  (if st.unnamed then "<span class=\"warn\">⚠ unnamed hypotheses</span>" else "") ++
  (if st.hole then "<span class=\"warn\">⚠ hole</span>" else "") ++
  (if st.termStep then "<span class=\"warn\">⚠ cases written as a recursor term</span>" else "")

def lineOf (st : Step) : String :=
  -- reasons that only repeat the sentence are dropped from the display
  let shownWhy := st.why.filter fun w => !(w.startsWith "induct on the derivation" || w.startsWith "invert")
  let why := if shownWhy.isEmpty then "" else
    s!" <span class=\"why\">{" · ".intercalate (shownWhy.map codeSpans)}</span>"
  let cls := s!"blk {st.role.tag}"
  s!"<div class=\"{cls}\" title=\"{htmlEscape st.src}\">{phrase st}{why}{findingsOf st}<span class=\"ln\">L{st.line}</span></div>"

def lineIn (cx : Ctx) (st : Step) : String :=
  (lineOf st).replace "class=\"blk " s!"class=\"blk {(catOf cx st).cls} "

def tagName (t : String) : String :=
  let t := (t.splitOn ".").getLast!
  if t.isEmpty || t == "[anonymous]" then "" else t

def contOf (tr : Tree) (st : Step) : List String :=
  let nest := (tr.nested.get? st.gid).getD []
  if st.fresh.isEmpty then (if nest.length == 1 then nest else []) else st.fresh

def isUnpack (st : Step) : Bool :=
  st.role == .frame && ["cases", "rcases", "obtain"].contains ((words st.src).head?.getD "")

/-- Findings of one theorem, for the verdict and for `--grade`. -/
def findingCount (steps : Array Step) : Nat :=
  (steps.filter fun st => st.leap || st.unnamed || st.hole).size

/-- Blocks of the block proof: every decision and frame step, and one "✓ routine" block
    for each place where routine takes over. -/
def blockCount (steps : Array Step) : Nat :=
  (steps.filter fun st => st.role != .mech || !st.extraRoutine).size

/-- Decisions the reader can see. -/
def visibleDecisions (steps : Array Step) : Nat := (steps.filter (·.role == .decision)).size

/-- Decisions the reader cannot see: each buried case, each unnamed handover, each hole.
    `extra` counts what the steps cannot show (a `sorry` the proof depends on). -/
def blockDistance (steps : Array Step) (extra : Nat := 0) : Nat :=
  extra + steps.foldl (init := 0) fun a st =>
    a + (if st.leap then max 1 st.hidden.length else 0) + (if st.unnamed then 1 else 0) +
      (if st.hole then 1 else 0) + (if st.termStep then 1 else 0)

/-- How close the written proof is to its block proof: visible decisions among all decisions.
    Steps that decide nothing (`show`, routine claims) do not move it. -/
def blockMatch (steps : Array Step) (extra : Nat := 0) : Nat :=
  let d := visibleDecisions steps
  let h := blockDistance steps extra
  if d + h == 0 then 100 else (100 * d) / (d + h)

/-- A run of unpacking steps (`cases h with | intro a h => cases h with …`) as one block,
    with the one-line `obtain` that replaces it. Returns (html, goal after the run). -/
def unpackRun (tr : Tree) (st : Step) : String × Option String := Id.run do
  let mut run := #[st]
  let mut next := match contOf tr st with | [c] => some c | _ => none
  for _ in [0:50] do
    match next.bind tr.stepOf.get? with
    | some s' =>
      if isUnpack s' && (contOf tr s').length == 1 then
        run := run.push s'; next := (contOf tr s').head?
      else break
    | none => break
  let after := (next.bind tr.stepOf.get?).map (·.hypsBefore) |>.getD (run.back!.hypsAfter)
  let new := after.filter fun h => !st.hypsBefore.contains h
  let src := (words st.src)
  let h0 := if src.head? == some "obtain" then src.getLast?.getD "" else (src.drop 1).head?.getD ""
  let hint := if run.size ≥ 2 then
      s!"<span class=\"hint\" title=\"replaces {run.size} cases steps\">💡 <code>obtain ⟨{", ".intercalate (new.map (·.1))}⟩ := {htmlEscape h0}</code></span>"
    else ""
  let srcs := "\n".intercalate (run.toList.map (·.src))
  (s!"<div class=\"blk logic frame\" title=\"{htmlEscape srcs}\">Unpack {m (texName h0.toName "mathit")}: {hypList new}{hint}</div>", next)

/-- Second axis of `--grade`: places that are block proofs already but could be shorter
    (a run of `cases … | intro` that one `obtain` replaces). Line ↦ suggested tactic. -/
def polishHints (steps : Array Step) : List (Nat × String) := Id.run do
  let tr := buildTree steps
  let mut out := []
  let mut seen : List String := []
  for st in steps do
    if !isUnpack st || seen.contains st.gid then continue
    let (html, _) := unpackRun tr st
    if (html.splitOn "💡").length > 1 then
      let code := (((html.splitOn "<code>").getD 1 "").splitOn "</code>").head!
      out := out ++ [(st.line, code.replace "&lt;" "<" |>.replace "&gt;" ">" |>.replace "&amp;" "&")]
    -- skip the rest of this run
    let mut next := (contOf tr st).head?
    for _ in [0:50] do
      match next.bind tr.stepOf.get? with
      | some s' => if isUnpack s' then seen := s'.gid :: seen; next := (contOf tr s').head? else break
      | none => break
  -- a detour: steps that end at the very goal they started from can be deleted
  let mut covered : List Nat := []
  for st in steps do
    if st.role == .mech || covered.contains st.line then continue
    let mut cur := st
    for _ in [0:20] do
      match cur.goalsAfter with
      | [g'] =>
        -- the same goal *and* the same hypotheses: a `have` that only adds a fact is no detour
        if g' == st.goalBefore && cur.hypsAfter == st.hypsBefore && cur.line > st.line then
          out := out ++ [(st.line, s!"-- lines {st.line}–{cur.line} come back to the goal they start from: delete them")]
          covered := covered ++ (List.range (cur.line - st.line + 1)).map (· + st.line)
          break
        match ((contOf tr cur).head?).bind tr.stepOf.get? with
        | some nxt => cur := nxt
        | none => break
      | _ => break
  return out

partial def renderGoal (cx : Ctx) (tr : Tree) (g : String) (fuel : Nat := 200) : String := Id.run do
  if fuel == 0 then return ""
  let mut out := ""
  let mut cur := g
  for _ in [0:200] do
    let some st := tr.stepOf.get? cur | return out
    let flagged := st.leap || st.hole || st.unnamed || st.termStep
    if st.role == .mech && !flagged then
      return out ++ s!"<div class=\"blk bg ok\" title=\"{htmlEscape st.src}\">✓ routine<span class=\"ln\">L{st.line}</span></div>"
    if st.role == .mech && flagged then
      return out ++ (lineIn cx st).replace "class=\"blk " "class=\"blk hyp "
    let nest := (tr.nested.get? st.gid).getD []
    let (cont, branches) :=
      if st.fresh.isEmpty then (if nest.length == 1 then (nest, []) else ([], nest))
      else (st.fresh, [])
    let cs := if branches.isEmpty && cont.length ≥ 2 then cont else branches
    if cs.length ≥ 2 then
      -- a C-shaped block: the step on top, one slot per case
      let mut slot := ""
      let mut routine : Array String := #[]
      for h : i in [0:cs.length] do
        let c := cs[i]
        let some cst := tr.stepOf.get? c | continue
        let tag := tagName ((st.freshTags[i]?.filter (· != "")).getD cst.tag)
        let hs := cst.hypsBefore.filter fun h => !st.hypsBefore.contains h
        let shown := if cst.goalBefore == "\\bot" && !hs.isEmpty then s!"given {hypList hs}, contradiction" else m cst.goalBefore
        let label := s!"<b>{tag}</b> {shown}"
        if cst.role == .mech then
          routine := routine.push tag
        else
          let given := if (hs.filter (·.2.2)).isEmpty || cst.goalBefore == "\\bot" then "" else s!"<div class=\"given\">given {givenList hs}</div>"
          slot := slot ++ s!"<details class=\"case\"><summary>{label}</summary><div class=\"cslot\">{given}{renderGoal cx tr c (fuel - 1)}</div></details>"
      if !routine.isEmpty then
        let names := ", ".intercalate routine.toList
        let line := if routine.size == cs.length then s!"all {routine.size} cases ({names}) ✓ routine"
          else s!"{names} ✓ routine"
        slot := s!"<div class=\"blk bg ok\">{line}</div>" ++ slot
      return out ++ s!"<div class=\"cblk {(catOf cx st).cls}\">{lineIn cx st}<div class=\"cslot\">{slot}</div><div class=\"cfoot\"></div></div>"
    if isUnpack st && cs.isEmpty then
      let (html, next) := unpackRun tr st
      out := out ++ html
      match next with
      | some c => cur := c; continue
      | none => return out
    out := out ++ lineIn cx st
    -- side proof (the proof of a `have`) folds under its block
    if !st.fresh.isEmpty then
      for sd in nest do
        out := out ++ s!"<details class=\"case side\"><summary>proof</summary><div class=\"cslot\">{renderGoal cx tr sd (fuel - 1)}</div></details>"
    match cont with
    | [c] => cur := c
    | _ => return out
  return out

/-- The proof's shape: what each thinking step does, ignoring names and routine steps. -/
def shapeOf (steps : Array Step) : String :=
  "|".intercalate (steps.toList.filter (fun st => !transparent st && st.role != .mech) |>.map fun st =>
    s!"{st.role.tag}:{(words st.src).head?.getD ""}:{st.fresh.length}:{",".intercalate st.freshTags}")

/-- One theorem: its statement, then the proof tree. -/
def shortName (n : Name) : String :=
  let s := (n.components.getLast?.getD n).toString
  if s.startsWith "_example" then "example" else s

def theoremSection (cx : Ctx) (name : Name) (statement : String) (steps : Array Step) (source : String)
    (sameAs : Option Name := none) (extra : Nat := 0) : String :=
  let tr := buildTree steps
  let root := ((steps.filter (!transparent ·))[0]?.map (·.gid)).getD ""
  let tree := renderGoal cx tr root
  let proof := match sameAs with
    | some o => s!"<details class=\"case same\"><summary>same proof shape as <a href=\"#{htmlEscape (shortName o)}\">{htmlEscape (shortName o)}</a></summary><div class=\"cslot\">{tree}</div></details>"
    | none => tree
  let n := blockDistance steps extra
  let verdict := if n == 0 then "<span class=\"verdict ok\">✓ block proof: nothing hidden</span>"
    else s!"<span class=\"verdict bad\">⚠ {n} hidden</span>"
  -- the second axis in the report too: lines that come back to where they started
  let detours := (polishHints steps).filter (fun (_, c) => c.startsWith "-- lines")
  let detourHtml := String.join (detours.map fun (_, c) =>
    s!"<div class=\"hint\">↺ {htmlEscape (String.ofList (c.toList.drop 3))}</div>")
  s!"<section id=\"{htmlEscape (shortName name)}\"><h2>{htmlEscape (shortName name)}{verdict}</h2>" ++
  s!"<div class=\"stmt\">{mathInline statement}</div><div class=\"proof\">{proof}</div>{detourHtml}" ++
  s!"<details class=\"src\"><summary>Lean</summary><pre>{htmlEscape source}</pre></details></section>"

/-- A theorem proved by a term: no steps, one block. -/
def termSection (name : Name) (statement : String) (spellsRecursor : Bool) : String :=
  let verdict := if spellsRecursor then "<span class=\"verdict bad\">⚠ 1 hidden</span>"
    else "<span class=\"verdict ok\">✓ block proof: nothing hidden</span>"
  let body := if spellsRecursor
    then "<div class=\"blk logic\">Term proof<span class=\"warn\">⚠ cases written as a recursor term</span></div>"
    else "<div class=\"blk logic\">Term proof: every ingredient is written in the term</div>"
  s!"<section id=\"{htmlEscape (shortName name)}\"><h2>{htmlEscape (shortName name)}{verdict}</h2>" ++
  s!"<div class=\"stmt\">{mathInline statement}</div><div class=\"proof\">{body}</div></section>"

def htmlReport (file : String) (sections : List String) : String :=
  "<!doctype html><html><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">" ++
  s!"<title>BeautiProof — {htmlEscape ((System.FilePath.mk file).fileName.getD file)}</title>" ++
  "<link rel=\"stylesheet\" href=\"https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css\">" ++
  "<script defer src=\"https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js\"></script>" ++
  "<script defer src=\"https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js\" " ++
  "onload=\"renderMathInElement(document.body,{delimiters:[{left:'\\\\(',right:'\\\\)',display:false}],throwOnError:false})\"></script>" ++
  s!"<style>{css}</style></head><body><h1>{htmlEscape ((file.splitOn "/").getLast!)}</h1>" ++
  "<div class=\"legend\"><i class=\"chip logic\"></i>logic<i class=\"chip defn\"></i>definition<i class=\"chip lemma\"></i>lemma<i class=\"chip bg\"></i>background<i class=\"chip hyp\"></i>hypothesis<span style=\"margin-left:1rem;color:#ea580c\">●</span> decision</div>" ++
  String.join sections ++ "</body></html>"

end BeautiProof
