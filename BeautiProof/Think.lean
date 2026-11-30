import BeautiProof.Frontend

/-! Experimental: split proof steps into "think" and "mechanical".

A step is mechanical when a fixed automation toolbox closes the goal
the step starts from. Otherwise the author had to decide something there. -/

open Lean Elab Meta

namespace BeautiProof

/-- What the canonical reader is allowed to treat as "no thought needed". -/
def defaultToolbox : String :=
  "first | rfl | decide | assumption | omega | (simp_all; done) | (simp_all <;> omega)"

def parseTactic (env : Environment) (src : String) : Except String Syntax :=
  Parser.runParserCategory env `tactic src

/-- Set by `--lemma-rule open`: a lemma written in a step that splits into cases need only serve
    the cases the toolbox cannot close (the default asks it to serve every case of the step). -/
initialize lemmaRuleOpen : IO.Ref Bool ← IO.mkRef false

/-- Set by `--toolbox "rfl | omega | simp_all"`: replaces the default alternatives. -/
initialize toolboxOverride : IO.Ref (Option (List String)) ← IO.mkRef none

/-- Project constants that state something (lemmas, `def`s of a proposition, constructors of a
    predicate). Whichever of them the simp set holds at a step is erased from the toolbox there,
    so `attribute [local simp] L` hides nothing. -/
initialize toolboxErase : IO.Ref (List Name) ← IO.mkRef []

/-- Project lemmas in any guise (user-written theorems, `def`s of a proposition, `Decidable`
    instances that answer with a proof). A goal the toolbox closes only through one of them is
    not routine. -/
initialize toolboxForbidden : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

/-- Hypotheses that stand for a lemma (`have h := L`): hypothesis ↦ the lemmas it names. The
    toolbox may not use them, and a case that uses one uses the lemma. -/
initialize toolboxAliases : IO.Ref (Std.HashMap FVarId (List Name)) ← IO.mkRef {}

/-- The environment right after the imports. The toolbox is parsed there, so a file cannot give
    `omega` or `decide` a syntax of its own and have the toolbox run that instead. -/
initialize toolboxParseEnv : IO.Ref (Option Environment) ← IO.mkRef none

def parseEnv : MetaM Environment := do
  return (← toolboxParseEnv.get).getD (← getEnv)

/-- The name of a case, in full (`inl.inr`), so that two cases never share a name. -/
def caseTag (n : Name) : String :=
  match n.eraseMacroScopes with
  | .anonymous => "_"
  | m => m.toString

/-- Case names made unique by position: the second `a` becomes `a#2`, so two cases never share a
    name even when Lean names both `a✝`. -/
def uniqTags (tags : List String) : List String := Id.run do
  let mut seen : Std.HashMap String Nat := {}
  let mut out := []
  for t in tags do
    let k := (seen.get? t).getD 0
    seen := seen.insert t (k + 1)
    out := out ++ [if k == 0 then t else s!"{t}#{k + 1}"]
  return out

/-- The project lemmas the simp set holds at this point: the toolbox runs without them. -/
def simpErase : MetaM (List Name) := do
  let st ← getSimpTheorems
  return (← toolboxErase.get).filter fun n => st.isLemma (.decl n)

/-- Heartbeats (×1000) one toolbox attempt may use, in the report and in the editor alike. -/
def toolboxHeartbeats : Nat := 8000

/-- The canonical reader's toolbox: what needs no thought. One definition for the report and
    the editor. `sa` is ` [defs]` (definitions the goal mentions, unfolded by `simp_all`);
    `invs` are hypotheses that may be inverted once. -/
def toolboxAlts (sa : String) (invs : List Name) (erase : List Name := []) : IO (List String) := do
  let erase := erase.map (fun n => s!"-{n}")
  let sa := if erase.isEmpty then sa
    else if sa.isEmpty then s!" [{", ".intercalate erase}]"
    else sa.dropRight 1 ++ ", " ++ ", ".intercalate erase ++ "]"
  let base := match ← toolboxOverride.get with
    | some l => l.map (·.replace "simp_all" s!"simp_all{sa}")
    | none => ["rfl", "decide", "assumption", "contradiction", "omega",
               s!"(simp_all{sa}; done)", s!"(simp_all{sa} <;> omega)"]
  let close := s!"first | {" | ".intercalate base}"
  return base ++ invs.map (fun h => s!"cases {h}") ++ invs.map (fun h => s!"(cases {h} <;> ({close}))")

/-- Does the toolbox close `g` on its own? -/
def closedByToolbox (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId)
    (tac : Syntax) : IO Bool := do
  let ci := { ci with mctx := mctx }
  let attempt : MetaM Bool := withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := toolboxHeartbeats * 1000 }) <|
      withoutModifyingState do
    try
      let gs ← Term.TermElabM.run' (Term.withoutErrToSorry
        (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic tac))))
      let pf ← instantiateMVars (.mvar g)
      return gs.isEmpty && !pf.hasSorry && !(← MonadLog.hasErrors)
    catch _ => return false
  try ci.runMetaM {} attempt catch _ => return false

/-- Toolbox syntax for one goal: definitions in the goal are unfolded, named indexed
    hypotheses may be inverted once. -/
def toolboxFor (g : MVarId) (defs : List Name) : MetaM Syntax := do
  let t ← instantiateMVars (← g.getType)
  let ds := defs.filter t.getUsedConstants.contains
  let sa := if ds.isEmpty then "" else s!" [{", ".intercalate (ds.map toString)}]"
  -- named hypotheses of an indexed inductive predicate (same rule as `inversionTargets`)
  let invs ← g.withContext do
    let mut out := []
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      let ty ← whnfR (← instantiateMVars d.type)
      let some r := ty.getAppFn.constName? | continue
      let .inductInfo ii ← getConstInfo r | continue
      if ii.numIndices > 0 && (← isProp ty) then out := d.userName :: out
    pure out
  let alts ← toolboxAlts sa invs (← simpErase)
  match parseTactic (← parseEnv) s!"first | {" | ".intercalate alts}" with
  | .ok stx => pure stx
  | .error e => throwError e

/-- Give inaccessible hypotheses (`h✝`) names, so the toolbox can invert them too:
    for routine work the reader does not care what a hypothesis is called. -/
def nameInaccessibles (g : MVarId) : MetaM MVarId := do
  let n := (← g.getDecl).lctx.foldl (init := 0) fun k d =>
    if !d.isImplementationDetail && d.userName.hasMacroScopes then k + 1 else k
  if n == 0 then return g
  let names := " ".intercalate ((List.range n).map (s!"bp_h{·}"))
  match parseTactic (← parseEnv) s!"rename_i {names}" with
  | .ok stx =>
    try
      match ← Term.TermElabM.run' (Tactic.run g (Tactic.evalTactic stx)) with
      | [g'] => return g'
      | _ => return g
    catch _ => return g
  | .error _ => return g

/-- Inside MetaM: does the toolbox close `g`? Each alternative gets its own budget, as in the
    editor, so one expensive alternative cannot starve the others. State is left untouched. -/
def toolboxClosesM (g : MVarId) (defs : List Name) : MetaM Bool := withoutModifyingState do
  let g ← (try nameInaccessibles g catch _ => pure g)
  let t ← instantiateMVars (← g.getType)
  let ds := defs.filter t.getUsedConstants.contains
  let sa := if ds.isEmpty then "" else s!" [{", ".intercalate (ds.map toString)}]"
  let invs ← g.withContext do
    let mut out := []
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      let ty ← whnfR (← instantiateMVars d.type)
      let some r := ty.getAppFn.constName? | continue
      let .inductInfo ii ← getConstInfo r | continue
      if ii.numIndices > 0 && (← isProp ty) then out := d.userName :: out
    pure out
  let forbidden ← toolboxForbidden.get
  let aliases ← toolboxAliases.get
  for a in ← toolboxAlts sa invs (← simpErase) do
    let .ok tac := parseTactic (← parseEnv) a | continue
    let ok ← withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := toolboxHeartbeats * 1000 }) <|
      withoutModifyingState do
        try
          let gs ← Term.TermElabM.run' (Term.withoutErrToSorry
            (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic tac))))
          let pf ← instantiateMVars (.mvar g)
          return gs.isEmpty && !pf.hasSorry && !(pf.getUsedConstants.any forbidden.contains) &&
            !(pf.hasAnyFVar aliases.contains)
        catch _ => return false
    if ok then return true
  return false

/-- Run `first` on `g`; return the case names of the goals it leaves that the toolbox
    cannot close. `none` if `first` does not run. -/
def openBranches (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) (first : Syntax)
    (defs : List Name) : IO (Option (List String)) := do
  let ci := { ci with mctx := mctx }
  try
    ci.runMetaM {} <| withCurrHeartbeats <| withoutModifyingState do
      let gs ← Term.TermElabM.run' (Term.withoutErrToSorry
        (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic first))))
      let tags := uniqTags (← gs.mapM fun (k : MVarId) => return caseTag (← k.getDecl).userName)
      let mut out := []
      for (k, tag) in gs.zip tags do
        if !(← toolboxClosesM k defs) then
          out := out ++ [tag]
      return some out
  catch _ => return none

/-- Case names of the goals in `gs` that the toolbox cannot close. -/
def openAmong (ci : ContextInfo) (mctx : MetavarContext) (gs : List MVarId) (defs : List Name) :
    IO (List String) := do
  try
    ({ ci with mctx := mctx }).runMetaM {} do
      let tags := uniqTags (← gs.mapM fun (k : MVarId) => return caseTag (← k.getDecl).userName)
      let mut out := []
      for (k, tag) in gs.zip tags do
        if !(← toolboxClosesM k defs) then
          out := out ++ [tag]
      return out
  catch _ => return []

/-- Does the toolbox close a fresh goal of type `ty` (in the context of `ctxGoal`)? -/
def toolboxClosesType (ci : ContextInfo) (mctx : MetavarContext) (ctxGoal : MVarId) (ty : Expr)
    (defs : List Name) : IO Bool := do
  try
    ({ ci with mctx := mctx }).runMetaM {} <| ctxGoal.withContext do
      let mv ← mkFreshExprMVar ty
      toolboxClosesM mv.mvarId! defs
  catch _ => return false

/-- The leftmost tactic of `a <;> b <;> c`. -/
partial def chainHead (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Tactic.«tactic_<;>_» then chainHead stx[0] else stx

/-- Tactics that are real steps written by the author (not combinators or macro output). -/
def isStepKind (k : Name) : Bool :=
  let s := match k with | .str _ s => s | _ => ""
  !(s ∈ ["tacticSeq", "tacticSeq1Indented", "byTactic", "null", "seq1", "paren",
         "focus", "withAnnotateState", "skip", "<;>", ";", "]",
         "tacticTry_", "withReducible", "eqRefl", "rewriteSeq", "inductionAlt",
         "inductionAlts", "cdot", "caseArg"])

def isOriginal (stx : Syntax) : Bool :=
  match stx.getHeadInfo with
  | .original .. => true
  | _ => false

/-- All argument lists of applications of `f` inside `e`. -/
partial def appsOf (f : Name) (e : Expr) (acc : Array (Array Expr) := #[]) : Array (Array Expr) :=
  let acc := if e.isAppOf f then acc.push e.getAppArgs else acc
  match e with
  | .app g a => appsOf f a (appsOf f g acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf f b (appsOf f t acc)
  | .letE _ t v b _ => appsOf f b (appsOf f v (appsOf f t acc))
  | .mdata _ e | .proj _ _ e => appsOf f e acc
  | _ => acc

/-- 1-based position of argument `pos` among the explicit arguments of `f`. -/
def explicitPos (f : Name) (pos : Nat) : MetaM Nat := do
  let info ← getConstInfo f
  let rec go (t : Expr) (i k : Nat) : Nat :=
    match t with
    | .forallE _ _ b bi => if i == pos then k + 1 else go b (i + 1) (if bi.isExplicit then k + 1 else k)
    | _ => pos + 1
  return go info.type 0 0

/-- See through instance projections: `xs ++ ys` becomes `List.append xs ys`. -/
partial def seeThrough (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 then return e
  match ← unfoldProjInst? e with
  | some e' => seeThrough e'.headBeta (fuel - 1)
  | none => return e

/-- Free variables that sit in a structurally recursive position of `e`,
    following nested recursive positions (`sum (xs ++ ys)` reaches `xs`). -/
partial def recVars (e : Expr) : MetaM (List (FVarId × String)) := do
  let e ← seeThrough e
  let mut out := []
  if let some f := e.getAppFn.constName? then
    if let some pos ← getStructuralRecArgPos? f then
      let args := e.getAppArgs
      if h : pos < args.size then
        let a := args[pos]
        let a' ← seeThrough a
        if let .fvar fv := a' then
          out := out ++ [(fv, s!"`{f}` recurses on")]
        else
          out := out ++ (← recVars a)
  for a in e.getAppArgs do
    out := out ++ (← recVars a)
  return out

/-- Free variables that appear somewhere a recursive function cannot see through. -/
partial def stuckVars (e : Expr) : MetaM (List FVarId) := do
  let e ← seeThrough e
  let mut out := []
  if let some f := e.getAppFn.constName? then
    if let some pos ← getStructuralRecArgPos? f then
      let args := e.getAppArgs
      if h : pos < args.size then
        let a ← seeThrough args[pos]
        if let some g := a.getAppFn.constName? then
          if let some p2 ← getStructuralRecArgPos? g then
            let inner := a.getAppArgs
            for h2 : j in [0:inner.size] do
              if j != p2 then
                if let .fvar fv ← seeThrough inner[j] then out := out ++ [fv]
  for a in e.getAppArgs do
    out := out ++ (← stuckVars a)
  return out

/-- Argument positions of `f` that change in its own recursive calls. -/
def varyingArgs (f : Name) : MetaM (List Nat) := do
  -- Lean cannot always make the equations (`failed to generate equational theorem`): no reason then
  let some eqns ← (try getEqnsFor? f catch _ => pure none) | return []
  let mut out : List Nat := []
  for eq in eqns do
    let info ← getConstInfo eq
    let found ← forallTelescope info.type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return ([] : List Nat)
      let lhsArgs := lhs.getAppArgs
      let mut acc : List Nat := []
      for call in appsOf f rhs do
        for h : i in [0:call.size] do
          if h' : i < lhsArgs.size then
            if call[i] != lhsArgs[i] then acc := acc ++ [i]
      return acc
    out := (out ++ found).eraseDups
  return out

/-- Why this induction: variable choice and `generalizing`. -/
def inductionReasons (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) :
    IO (List String) := do
  let ci := { ci with mctx := mctx }
  try ci.runMetaM {} do g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut out := #[]
    let rv ← recVars t
    let stuck ← stuckVars t
    let mut seen : List FVarId := []
    for (fv, why) in rv do
      if stuck.contains fv || seen.contains fv then continue
      seen := fv :: seen
      out := out.push s!"{why} `{(← fv.getDecl).userName}`"
    for fv in stuck.eraseDups do
      out := out.push s!"`{(← fv.getDecl).userName}` would get stuck"
    -- generalizing
    for f in t.getUsedConstants do
      let some pos ← getStructuralRecArgPos? f | continue
      let vary ← varyingArgs f
      for args in appsOf f t do
        for i in vary do
          if h : i < args.size then
            if i != pos then
              if let .fvar fv := args[i] then
                let n := (← fv.getDecl).userName
                out := out.push s!"generalize `{n}`: `{f}` changes it"
    return out.toList.eraseDups
  catch _ => return []

end BeautiProof
