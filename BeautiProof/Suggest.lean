import BeautiProof.Flow

/-! Block suggestions for an open goal (`sorry`).

Every suggested block is run by Lean first; only blocks that apply are kept.
For each kept block the goals it leaves are explored a few levels deep, so the
editor can offer the next blocks without running Lean again. -/

open Lean Elab Meta

namespace BeautiProof

structure SCtx where
  thms   : List Name          -- theorems of this file (lemma blocks)
  defs   : List Name          -- definitions of this file (unfolded by routine)
  self   : Name               -- the theorem being proved
  budget : IO.Ref Nat
  selfType : Option Expr := none   -- its statement: a lemma with the same statement is not a suggestion
  forbidden : List Name := []      -- lemmas that are, or are proved from, a theorem with that statement

structure Cand where
  phrase : String
  cat    : String
  lean   : String
  why    : String := ""
  input  : Bool := false      -- needs a term from the user, written in LaTeX
  shape  : String := ""       -- "exists": one goal after it · "have": claim proof, then the rest

def mt (tex : String) : String := "\\(" ++ tex ++ "\\)"

def parseTac (src : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tactic src with
  | .ok s => return s
  | .error e => throwError e

/-- Run `src` on `g`. `some goals` if it applies cleanly. State is NOT restored. -/
def tryTac (g : MVarId) (src : String) : TermElabM (Option (List MVarId)) := do
  let errsBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  -- a block that times out simply does not apply (heartbeat errors are runtime exceptions)
  -- heartbeats are counted from now: earlier exploration must not eat this block's budget
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := toolboxHeartbeats * 1000 }) do
    tryCatchRuntimeEx (do
      let stx ← parseTac src
      let gs ← Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic stx))
      let errsAfter := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
      if errsAfter > errsBefore then return none
      if (← instantiateMVars (.mvar g)).hasSorry then return none
      return some gs)
      (fun e => do
        if (← IO.getEnv "BP_DEBUG").isSome then
          IO.eprintln s!"[bp]   {src} failed: {← e.toMessageData.toString}\n{← ppGoal g}"
        return none)

def accessible (g : MVarId) : MetaM (List LocalDecl) := g.withContext do
  return (← getLCtx).foldl (init := []) fun acc d =>
    if d.isImplementationDetail || d.userName.hasMacroScopes then acc else acc ++ [d]

def freshName (base : String) (taken : List String) : String := Id.run do
  if !taken.contains base then return base
  for i in [1:50] do
    let n := s!"{base}{i}"
    if !taken.contains n then return n
  return base ++ "'"

/-- The tactic that closes `g` without thought, if any. -/
def findRoutine (cx : SCtx) (g : MVarId) : TermElabM String := do
  let t ← g.withContext do instantiateMVars (← g.getType)
  let defs := cx.defs.filter t.getUsedConstants.contains
  let sa := if defs.isEmpty then "" else s!" [{", ".intercalate (defs.map toString)}]"
  let invs ← inversionTargets g
  -- try short forms first: one tactic, `cases h`, then `cases h <;> one tactic`
  let all ← toolboxAlts sa invs (← simpErase)
  let singles := all.filter fun a => !a.startsWith "cases" && !a.startsWith "(cases"
  let plain (a : String) := if a.startsWith "(" && a.endsWith "; done)" then (a.drop 1).dropRight 7 |>.toString else a
  let alts := singles ++ invs.map (fun h => s!"cases {h}") ++
    (invs.foldl (init := []) fun acc h => acc ++ singles.map (fun b => s!"(cases {h} <;> {plain b})")) ++ all
  let forbidden ← toolboxForbidden.get
  for a in alts do
    let s ← saveState
    let r ← tryTac g a
    -- the same rule as the report: a project lemma in the proof means it was not routine
    let clean ← if r == some [] then do
        let pf ← instantiateMVars (.mvar g)
        pure !(pf.getUsedConstants.any forbidden.contains)
      else pure false
    s.restore
    -- show `simp_all [sum]`, not `(simp_all [sum]; done)`
    if clean then return (if a.startsWith "(" && a.endsWith "; done)" then (a.drop 1).dropRight 7 |>.toString else a)
  return ""

/-- Names for an `obtain ⟨…⟩` pattern of an ∃/∧ chain. -/
partial def unpackNames (e : Expr) (taken : List String) : List String :=
  if e.isAppOfArity ``Exists 2 then
    match e.appArg! with
    | .lam n _ b _ =>
      let x := freshName (n.eraseMacroScopes.toString) taken
      x :: unpackNames b (x :: taken)
    | _ => [freshName "h" taken]
  else if e.isAppOfArity ``And 2 then
    let l := unpackNames e.appFn!.appArg! taken
    l ++ unpackNames e.appArg! (l ++ taken)
  else [freshName "h" taken]

def lastConcl : Expr → Expr
  | .forallE _ _ b _ => lastConcl b
  | e => e

def candidates (cx : SCtx) (g : MVarId) : TermElabM (Array Cand) := g.withContext do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  -- the shape a reader sees once definitions are unfolded (`IsNormalForm t` is `¬ ∃ t', …`)
  let shape ← whnf tgt
  let hyps ← accessible g
  let taken := hyps.map (·.userName.toString)
  let mut out : Array Cand := #[]
  -- 1. unpack hypotheses (∃ / ∧), split ∨
  for d in hyps do
    let ty ← whnf (← instantiateMVars d.type)
    let h := d.userName.toString
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let ns := unpackNames ty (taken.filter (· != h))
      out := out.push { phrase := s!"Unpack {mt (texName d.userName "mathit")}", cat := "logic",
                        lean := s!"obtain ⟨{", ".intercalate ns}⟩ := {h}" }
    if ty.isAppOfArity ``Or 2 then
      out := out.push { phrase := s!"Case analysis on {mt (texName d.userName "mathit")}", cat := "logic",
                        lean := s!"rcases {h} with {h} | {h}" }
  -- 2. the shape of the goal
  if shape.isForall || shape.isAppOfArity ``Not 1 then
    let mut ns := #[]
    let mut t := shape
    let mut tk := taken
    if shape.isAppOfArity ``Not 1 then
      let n := freshName "h" tk; ns := ns.push n; tk := n :: tk
    else
      for _ in [0:8] do
        match t with
        | .forallE n ty b _ =>
          let prop ← if ty.hasLooseBVars then pure false else isProp ty
          let base := if n.hasMacroScopes || n.isAnonymous then
              (if prop then "h" else "x") else n.eraseMacroScopes.toString
          let x := freshName base tk
          ns := ns.push x; tk := x :: tk; t := b
        | _ => break
    out := out.push { phrase := s!"Assume {", ".intercalate (ns.toList.map fun n => mt (texName n.toName "mathit"))}",
                      cat := "logic", lean := s!"intro {" ".intercalate ns.toList}" }
  if shape.isAppOfArity ``And 2 || shape.isAppOfArity ``Iff 2 then
    out := out.push { phrase := "Prove each part", cat := "logic", lean := "constructor" }
  if shape.isAppOfArity ``Or 2 then
    out := out.push { phrase := "Prove the left side", cat := "logic", lean := "left" }
    out := out.push { phrase := "Prove the right side", cat := "logic", lean := "right" }
  if shape.isAppOfArity ``Exists 2 then
    let x := match shape.appArg! with | .lam n .. => n.eraseMacroScopes | _ => `x
    out := out.push { phrase := s!"Take {mt (texName x "mathit")} := ▢", cat := "logic",
                      lean := "exists ▢", input := true, shape := "exists" }
  -- 3. rules of an inductive goal
  if let some r := tgt.getAppFn.constName? then
    if let .inductInfo ii ← getConstInfo r then
      if (← isProp tgt) && ![``Exists, ``And, ``Or, ``Iff, ``Eq, ``True, ``False].contains r then
        for c in ii.ctors do
          let short := ".".intercalate ((c.components.drop (c.components.length - 2)).map toString)
          out := out.push { phrase := s!"By rule {mt s!"\\mathsf\{{texEscape short}}"}", cat := "defn",
                            lean := s!"apply {c}" }
  -- 4. induction on a term the goal recurses on
  let rv ← recVars tgt
  let stuck ← stuckVars tgt
  let mut seen : List FVarId := []
  for (fv, why) in rv do
    if stuck.contains fv || seen.contains fv then continue
    seen := fv :: seen
    let n := (← fv.getDecl).userName
    -- generalize the arguments that change in recursive calls
    let mut gen := #[]
    for f in tgt.getUsedConstants do
      let some pos ← getStructuralRecArgPos? f | continue
      for i in ← varyingArgs f do
        for args in appsOf f tgt do
          if h : i < args.size then
            if i != pos then
              if let .fvar v := args[i] then
                let vn := (← v.getDecl).userName.toString
                if !gen.contains vn then gen := gen.push vn
    let genS := if gen.isEmpty then "" else s!" generalizing {" ".intercalate gen.toList}"
    out := out.push { phrase := s!"Induction on {mt (texName n "mathit")}" ++
                        (if gen.isEmpty then "" else s!", for every {", ".intercalate (gen.toList.map fun v => mt (texName v.toName "mathit"))}"),
                      cat := "logic", lean := s!"induction {n}{genS}", why := s!"{why} {n}" }
  -- 5. derivations in the context
  for d in hyps do
    let ty ← whnfR (← instantiateMVars d.type)
    let some r := ty.getAppFn.constName? | continue
    let .inductInfo ii ← getConstInfo r | continue
    if ii.numIndices > 0 && (← isProp ty) then
      let h := mt (texName d.userName "mathit")
      out := out.push { phrase := s!"Which rule derived {h}?", cat := "logic", lean := s!"cases {d.userName}" }
      out := out.push { phrase := s!"Induction on the derivation {h}", cat := "logic", lean := s!"induction {d.userName}" }
  -- 6. rewrite with an equation in the context
  for d in hyps do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 then
      out := out.push { phrase := s!"Rewrite with {mt (texName d.userName "mathit")}", cat := "hyp",
                        lean := s!"rw [{d.userName}]" }
  -- 7. lemmas of the project whose conclusion fits
  let head := tgt.getAppFn.constName?
  for l in cx.thms do
    -- only lemmas proved before this point are available here
    if l == cx.self || !(← getEnv).contains l || cx.forbidden.contains l then continue
    let ty ← instantiateMVars (← inferType (← mkConstWithFreshMVarLevels l))
    -- citing the very statement being proved (e.g. the original of a re-stated exercise) is no help
    if let some st := cx.selfType then
      if ← withoutModifyingState (isDefEq ty st) then continue
    if (lastConcl ty).getAppFn.constName? == head then
      let short := (l.components.getLast?.getD l).toString
      out := out.push { phrase := s!"By {mt s!"\\mathsf\{{texEscape short}}"}", cat := "lemma", lean := s!"apply {l}" }
  -- 8. a claim the user states in LaTeX (a `have`)
  let h := freshName "h" taken
  out := out.push { phrase := s!"Claim {mt (texName h.toName "mathit")} : ▢", cat := "lemma",
                    lean := s!"have {h} : ▢ := by", input := true, shape := "have" }
  return out

/-- Constants a reader may name in this goal: short name ↦ full name. -/
def namesIn (g : MVarId) : MetaM (List (String × String)) := g.withContext do
  let mut es := #[← instantiateMVars (← g.getType)]
  for d in ← accessible g do es := es.push (← instantiateMVars d.type)
  let mut out : List (String × String) := []
  for e in es do
    for c in e.getUsedConstants do
      if c.isInternal then continue
      -- constructors of the types in play are nameable too (`succ`, `zero`)
      let more ← match ← getConstInfo c with
        | .inductInfo ii => pure ii.ctors
        | _ => pure []
      for n in c :: more do
        let short := (n.components.getLast?.getD n).toString
        -- instances and class methods are not things a mathematician writes
        if short.startsWith "inst" || (← isInstance n) || (← getEnv).isProjectionFn n then continue
        if !(out.any (·.1 == short)) then out := (short, n.toString) :: out
  return out

/-- Name the inaccessible variables of a new goal so the next blocks can mention them. -/
def nameGoal (g : MVarId) (single : Bool) : TermElabM (MVarId × String × String) := do
  let decl ← g.getDecl
  let tag := match decl.userName.eraseMacroScopes with
    | .str _ s => s | _ => ""
  let taken := (← accessible g).map (·.userName.toString)
  let inacc := decl.lctx.foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && d.userName.hasMacroScopes then acc.push d else acc
  let mut names := #[]
  let mut tk := taken
  for d in inacc do
    let n := freshName (d.userName.eraseMacroScopes.toString) tk
    names := names.push n; tk := n :: tk
  let ns := " ".intercalate names.toList
  let mut g' := g
  if !names.isEmpty then
    let s ← saveState
    match ← tryTac g s!"rename_i {ns}" with
    | some [k] => g' := k
    | _ => s.restore
  let header := if single then "" else s!"case {if tag.isEmpty then "_" else tag}{if names.isEmpty then "" else " " ++ ns} =>"
  let pre := if single && !names.isEmpty then s!"rename_i {ns}" else ""
  return (g', header, pre)

partial def explore (cx : SCtx) (g : MVarId) (depth : Nat) (header pre : String) : TermElabM Json :=
  withCurrHeartbeats do
  let goal ← g.withContext do toLatex (← instantiateMVars (← g.getType))
  let hyps ← g.withContext do
    (← accessible g).filterMapM fun d => do
      let ty ← instantiateMVars d.type
      if ← isProp ty then return some s!"{texName d.userName "mathit"} : {← toLatex ty}" else return none
  let names ← namesIn g
  let locals ← g.withContext do return (← accessible g).map (·.userName.toString)
  let base := [("goal", toJson goal), ("hyps", toJson hyps), ("header", toJson header), ("pre", toJson pre),
               ("names", toJson (names.map fun (a, b) => [a, b])), ("locals", toJson locals)]
  let routine ← findRoutine cx g
  if routine != "" then return Json.mkObj (base ++ [("routine", toJson routine), ("suggs", Json.arr #[])])
  if depth == 0 || (← cx.budget.get) == 0 then
    return Json.mkObj (base ++ [("routine", toJson ""), ("suggs", Json.arr #[]), ("more", toJson true)])
  cx.budget.modify (· - 1)
  let mut suggs := #[]
  let cands ← tryCatchRuntimeEx (candidates cx g) (fun _ => pure #[])
  -- cheap, non-branching blocks first; induction and claims last
  let rank (c : Cand) : Nat :=
    if c.input then 9 else if c.lean.startsWith "induction" then 6 else if c.lean.startsWith "cases" then 5 else 1
  let cands := cands.qsort (fun a b => rank a < rank b)
  let mut left := cands.size
  for c in cands do
    left := left - 1
    if suggs.size ≥ 10 then break
    let item := [("phrase", toJson c.phrase), ("cat", toJson c.cat), ("lean", toJson c.lean),
                 ("why", toJson c.why), ("input", toJson c.input), ("shape", toJson c.shape)]
    if c.input then
      suggs := suggs.push (Json.mkObj (item ++ [("kids", Json.arr #[])])); continue
    let s ← saveState
    let res ← tryTac g c.lean
    if (← IO.getEnv "BP_DEBUG").isSome then IO.eprintln s!"[bp] {c.lean}: {res.isSome}"
    match res with
    | some gs =>
      let single := gs.length == 1
      -- this block's subtree may use only its share of what is left
      let rem ← cx.budget.get
      let share := max 3 (rem / (left + 1))
      let sub ← IO.mkRef (min share rem)
      let cx' := { cx with budget := sub }
      let mut kids := #[]
      for k in gs do
        let (k', h, p) ← nameGoal k single
        kids := kids.push (← explore cx' k' (depth - 1) h p)
      cx.budget.set (rem - (min share rem - (← sub.get)))
      s.restore
      suggs := suggs.push (Json.mkObj (item ++ [("kids", Json.arr kids)]))
    | none => s.restore
  return Json.mkObj (base ++ [("routine", toJson ""), ("suggs", Json.arr suggs)])

end BeautiProof
