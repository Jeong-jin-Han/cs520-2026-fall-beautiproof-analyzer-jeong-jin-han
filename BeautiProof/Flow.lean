import BeautiProof.Think
import BeautiProof.Latex
import Std.Data.HashMap
import Std.Data.HashSet

/-! Proof flow: every author-written step, with its role.

* `mech`     — below the mechanical frontier: the toolbox closes its goal.
* `decision` — above the frontier, and the author chose something
               (what to induct on, a witness, a lemma, a new claim).
* `frame`    — above the frontier, but only builds structure (`intro`, `case`). -/

open Lean Elab Meta

namespace BeautiProof

inductive Role | decision | frame | mech
  deriving BEq, Repr, Inhabited

def Role.tag : Role → String
  | .decision => "DECIDE" | .frame => "frame" | .mech => "mech"

/-- A local hypothesis as shown to the reader: name, LaTeX type, is it a proposition. -/
abbrev Hyp := String × String × Bool

structure Step where
  decl       : Name
  line       : Nat
  col        : Nat
  src        : String
  role       : Role
  why        : List String
  goalBefore : String
  goalsAfter : List String
  gid        : String          -- the goal this step works on
  fresh      : List String     -- goals this step creates
  p0         : Nat             -- source range
  p1         : Nat
  tag        : String          -- case name of the goal (`zero`, `cons`, …)
  hypsBefore : List Hyp
  hypsAfter  : List Hyp        -- hypotheses of the first goal after the step
  freshTags  : List String     -- case names of `fresh`
  aliasOf    : String          -- an earlier open goal that became this one (`case x =>` renames)
  witness    : String          -- `x := w` when the step proves an `∃` by giving `w`
  leap       : Bool := false   -- hidden leap: a decision is buried in automation
  leapSize   : Nat := 0        -- how many cases it buries
  hidden     : List (String × List String) := []  -- buried case ↦ what its proof term uses
  unnamed    : Bool := false   -- hypotheses were introduced without names
  hole       : Bool := false   -- `sorry`, `admit`, `native_decide`
  extraRoutine : Bool := false -- a line inside a part one "✓ routine" block already covers
  termStep   : Bool := false   -- `exact`/`refine` with a recursor or match written as a term
  deriving Inhabited

/-- Automation stronger than the toolbox: whatever it closes beyond routine, the reader cannot redo. -/
def strongWords : List String :=
  ["grind", "aesop", "linarith", "nlinarith", "norm_num", "tauto", "exact?", "apply?", "positivity",
   "solve_by_elim", "apply_rules", "trivial"]

/-- Constructors that pick one option among several: using them is a choice, not a forced step. -/
def choiceCtors : List Name := [``Or.inl, ``Or.inr, ``Exists.intro, ``Sum.inl, ``Sum.inr, ``PSum.inl, ``PSum.inr]

/-- Tactics that finish goals without showing how. -/
def automationWords : List String :=
  ["simp", "simp_all", "simpa", "aesop", "grind", "omega", "linarith", "nlinarith", "decide",
   "norm_num", "exact?", "apply?", "tauto", "trivial", "repeat", "first", "all_goals", "any_goals", "iterate"]

partial def mvarsIn (e : Expr) (acc : Array MVarId := #[]) : Array MVarId :=
  match e with
  | .mvar m => acc.push m
  | .app f a => mvarsIn a (mvarsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => mvarsIn b (mvarsIn t acc)
  | .letE _ t v b _ => mvarsIn b (mvarsIn v (mvarsIn t acc))
  | .mdata _ e | .proj _ _ e => mvarsIn e acc
  | _ => acc

/-- Which still-unhandled goal was turned into `g` (by assignment or delayed assignment)? -/
def findAlias (mctx : MetavarContext) (g : MVarId) (cands : List MVarId) : String := Id.run do
  for c in cands do
    if c == g then continue
    let (e, _) := instantiateMVarsCore mctx (.mvar c)
    for x in mvarsIn e do
      if x == g then return c.name.toString
      if let some d := mctx.dAssignment.find? x then
        if d.mvarIdPending == g then return c.name.toString
  return ""

def hypsOf (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) : IO (List Hyp) :=
  ({ ci with mctx := mctx }).runMetaM {} do g.withContext do
    let mut out := []
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      let ty ← instantiateMVars d.type
      out := out ++ [(d.userName.toString, ← toLatex ty, ← isProp ty)]
    return out

def decisionWords : List String :=
  ["induction", "cases", "rcases", "obtain", "exists", "use", "refine", "refine'", "apply",
   "have", "calc", "left", "right", "exfalso", "rw", "rewrite", "generalize", "specialize",
   "by_cases", "match", "subst", "contradiction", "injection", "unfold"]

def words (s : String) : List String :=
  (s.splitOn " ").filter (· ≠ "")

/-- Role of a step above the frontier. -/
def roleAbove (src : String) (localNames : List Name) : Role :=
  match words src with
  | "exact" :: [arg] => if localNames.contains arg.toName then .frame else .decision
  | "exact" :: _ => .decision
  | "simp" :: _ => if (src.splitOn "[").length > 1 then .decision else .frame
  | "unfold" :: _ => .frame
  | "contradiction" :: _ => .frame
  | w :: _ => if decisionWords.contains w then .decision else .frame
  | [] => .frame

/-- `induction h` / `cases h` on a hypothesis of an inductive relation. -/
def relationReasons (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId)
    (kw target : String) : IO (List String) := do
  let ci := { ci with mctx := mctx }
  ci.runMetaM {} do g.withContext do
    let some d := (← getLCtx).findFromUserName? target.toName | return []
    let ty ← whnfR (← instantiateMVars d.type)
    let some r := ty.getAppFn.constName? | return []
    let .inductInfo ii ← getConstInfo r | return []
    if ii.numIndices == 0 then return []
    let args := ty.getAppArgs
    let idx := args.extract (args.size - ii.numIndices) args.size
    let idxS ← idx.toList.mapM fun e => return s!"`{← ppExpr e}`"
    let tgt ← instantiateMVars (← g.getType)
    let shared := idx.toList.filter fun e => e.isFVar && tgt.containsFVar e.fvarId!
    let sharedS ← shared.mapM fun e => return s!"`{← ppExpr e}`"
    if kw == "induction" then
      let _ := sharedS
      return [s!"induct on the derivation `{target}`"]
    else
      let _ := idxS
      return [s!"invert `{target}`"]

/-- Equality plumbing every rewrite produces; not worth showing as "what a case uses". -/
def plumbing : List Name :=
  [``congrArg, ``congrFun, ``congr, ``Eq.mpr, ``Eq.mp, ``Eq.symm, ``Eq.trans, ``Eq.refl, ``id,
   ``of_eq_true, ``eq_self, ``eq_true, ``rfl, ``Eq.ndrec, ``Eq.rec, ``HEq.refl, ``True.intro,
   ``congrFun', ``Decidable.byContradiction, ``Classical.byContradiction, ``absurd, ``Not.intro,
   ``List.cons, ``List.nil, ``Nat.succ, ``Nat.zero]

/-- `((t))` ↦ `t`. -/
def peelParens : Nat → String → String
  | 0, t => t
  | n + 1, t =>
    let t := t.trimAscii.toString
    if t.startsWith "(" && t.endsWith ")" then peelParens n ((t.drop 1).dropRight 1).toString else t

/-- Atoms (keywords) of a piece of syntax, in order. Comments and layout play no part. -/
partial def atomsOf (stx : Syntax) : Array String :=
  match stx with
  | .atom _ v => #[v]
  | .node _ _ args => args.foldl (init := #[]) fun acc a => acc ++ atomsOf a
  | _ => #[]

/-- Identifiers written in a piece of syntax. -/
partial def identsOf (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ n _ => #[n]
  | .node _ _ args => args.foldl (init := #[]) fun acc a => acc ++ identsOf a
  | _ => #[]

/-- Syntax kinds that occur in a piece of syntax. -/
partial def kindsOf (stx : Syntax) : Array Name :=
  match stx with
  | .node _ k args => args.foldl (init := #[k]) fun acc a => acc ++ kindsOf a
  | _ => #[]

/-- What runs on every case of a chain `t <;> b₁ <;> b₂`: the right-hand sides. -/
partial def chainBodies (stx : Syntax) : List Syntax :=
  if stx.getKind == ``Lean.Parser.Tactic.«tactic_<;>_» then chainBodies stx[0] ++ [stx[2]] else []

/-- The step as one line: comments dropped, layout collapsed. -/
def oneLine (src : String) : String :=
  let lines := (src.splitOn "\n").map fun l => ((l.splitOn "--").head!).trimAscii.toString
  " ".intercalate (lines.filter (· != ""))

/-- Auxiliary lemmas Lean makes on the way (`d._simp_1_1`, `d.proof_1`, and `d._proof_1_2`, where
    `grind` puts its whole proof): opened, not reported. -/
def isAuxLemmaName (n : Name) : Bool :=
  n.components.any fun c => match c with
    | .str _ s => s.startsWith "_simp_" || s.startsWith "_auxLemma" || s.startsWith "_proof_" ||
        (s.startsWith "proof_" && s.length > 6 && (s.toList.drop 6).all Char.isDigit)
    | _ => false

/-- `f.eq_1`, `f.eq_def`, `f.eq_unfold`: unfolding `f`, never a decision of its own. -/
def isEqnLemma (n : Name) : Bool :=
  match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

/-- Names Lean gives to what it generates for a definition or an inductive type. A theorem without
    a source range counts as generated only with such a name (meta code can add a lemma without
    a range, and it is still a lemma). -/
def isGeneratedName (n : Name) : Bool :=
  isEqnLemma n || isAuxLemmaName n ||
  n.components.any fun c => match c with
    | .str _ s => s == "injEq" || s == "inj" || s == "sizeOf_spec" || s == "induct" || s == "mutual_induct" ||
        s.startsWith "match_" || s == "splitter" || s.startsWith "fun_cases" || s == "noConfusion" ||
        s.startsWith "_" || s == "below" || s == "ibelow"
    | _ => false

/-- `simp_all?` and `simp_all!` are `simp_all` for every purpose of the judgment. -/
def normTac (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => c == '?' || c == '!')).reverse

/-- A statement that is a lemma: a `∀`/`→`, or a conjunction with one inside. -/
partial def containsForall (e : Expr) : Bool :=
  e.isForall || (e.isAppOfArity ``And 2 && (containsForall e.appFn!.appArg! || containsForall e.appArg!))

def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ e => stripLams e
  | e => e

/-- `instance : Decidable p := isTrue h` is a lemma in disguise, not a decision procedure. -/
def answersByProof (v : Expr) : Bool :=
  (stripLams v).isAppOf ``Decidable.isTrue || (stripLams v).isAppOf ``Decidable.isFalse

def isRecursorName : Name → Bool
  | .str _ s => s == "rec" || s == "casesOn" || s == "brecOn" || s == "recOn" ||
                s == "recAux" || s == "casesAuxOn" || s == "strongRecOn" || s == "strongRec" ||
                s == "strongInductionOn" || s == "inductionOn" || s == "binductionOn"
  | _ => false

/-- Definitions Lean generates (`casesOn`, `recOn`, `below`, matchers…): their type can be a
    proposition, but they are the machinery of a proof, not a lemma. -/
def isGeneratedDef (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || isMatcherCore env n || isRecursorName n

partial def proofConstsGo (self : Name) (isLemma : Name → Bool) (e : Expr) (seen : NameSet)
    (thms ctors : List Name) : MetaM (NameSet × List Name × List Name) := do
  let mut seen := seen
  let mut thms := thms
  let mut ctors := ctors
  for c in e.getUsedConstants do
    if seen.contains c then continue
    seen := seen.insert c
    -- generated means "no source range", not "a name that looks generated"
    let written := (← findDeclarationRanges? c).isSome
    if isAuxLemmaName c && !written then
      if let some v := ((← getEnv).find? c).bind (·.value? (allowOpaque := true)) then
        let (s', t', c') ← proofConstsGo self isLemma v seen thms ctors
        seen := s'; thms := t'; ctors := c'
      continue
    if (c.isInternal && !isPrivateName c && !written) || c == self || plumbing.contains c then continue
    match (← getEnv).find? c with
    | some (.thmInfo _) => if !(← isInstance c) || isLemma c then thms := thms ++ [c]
    | some (.ctorInfo _) => ctors := ctors ++ [c]
    | some (.defnInfo d) =>
      if ← isInstance c then
        if isLemma c || answersByProof d.value then thms := thms ++ [c]
      else if !(isGeneratedDef (← getEnv) c) then
        if ← (try isProp d.type catch _ => pure false) then thms := thms ++ [c]
    | some (.opaqueInfo o) => if ← (try isProp o.type catch _ => pure false) then thms := thms ++ [c]
    | some (.axiomInfo _) => thms := thms ++ [c]
    | _ => pure ()
  return (seen, thms, ctors)

/-- Theorems and constructors a proof term uses (instances left out). A `def` whose type is a
    proposition and a `Decidable` instance that answers with a proof count as theorems.
    `self`, the declaration being proved, is never reported. -/
def proofConsts (e : Expr) (self : Name := .anonymous) (isLemma : Name → Bool := fun _ => false) :
    MetaM (List Name × List Name) := do
  let (_, t, c) ← proofConstsGo self isLemma e {} [] []
  return (t, c)


/-- Curry–Howard: the cases of a proof by induction or case analysis are the minor premises
    of the first recursor in its term. Constructor name ↦ minor premise. -/
def branchesOf (e : Expr) : MetaM (List (String × Expr)) := do
  let some app := e.find? (fun x => (x.getAppFn.constName?.map isRecursorName).getD false) | return []
  let some c := app.getAppFn.constName? | return []
  let .inductInfo ii ← getConstInfo c.getPrefix | return []
  let args := app.getAppArgs
  let first := if c.componentsRev.head?.map (·.toString) == some "casesOn"
    then ii.numParams + 1 + ii.numIndices + 1 else ii.numParams + 1
  let mut out := []
  for h : i in [0:ii.ctors.length] do
    if let some m := args[first + i]? then
      out := out ++ [((ii.ctors[i].components.getLast?.getD .anonymous).toString, m)]
  return out

/-- Constructor applications in `e` that make a choice: a constructor of a predicate where more
    than one constructor fits the type at that point (`Or.inl`, a user's `Either.l`, one
    congruence rule of a step relation), or one that picks a witness (`Exists.intro`). -/
partial def choicesInGo (fuel : Nat) (e : Expr) : MetaM (List Name) := do
  let found ← IO.mkRef ([] : List Name)
  let pre (x : Expr) : MetaM TransformStep := do
    let some c := x.getAppFn.constName? | return .continue
    let some (.ctorInfo cv) := (← getEnv).find? c | return .continue
    if x.getAppNumArgs != cv.numParams + cv.numFields then return .continue
    if choiceCtors.contains c then found.modify (c :: ·); return .continue
    let some (.inductInfo ii) := (← getEnv).find? cv.induct | return .continue
    if ii.ctors.length < 2 then return .continue
    let ty ← try inferType x catch _ => return .continue
    if !(← try isProp ty catch _ => pure false) then return .continue
    let mut fits := 0
    for c' in ii.ctors do
      let fit ← withCurrHeartbeats <|
        withTheReader Core.Context (fun k => { k with maxHeartbeats := 2000 * 1000 }) <|
        withoutModifyingState <| withNewMCtxDepth do
          try
            let (_, _, concl) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels c'))
            -- a rule whose conclusion fits any goal (`Multi.step : … → Multi R x z`, transitivity)
            -- is no rival to the rule that fits this goal exactly (`Multi.refl`)
            let idx := (concl.getAppArgs.toList.drop ii.numParams)
            if c' != c && !idx.isEmpty && idx.all (·.isMVar) && idx.eraseDups.length == idx.length then pure false
            else isDefEq concl ty
          catch _ => pure false
      if fit then fits := fits + 1
    if fits ≥ 2 then found.modify (c :: ·)
    return .continue
  try let _ ← Meta.transform e (pre := pre) catch _ => pure ()
  -- `simp [C₁, C₂]` moves the constructor it picked into an auxiliary lemma (`d._simp_1_2`):
  -- look inside, as `proofConsts` does, or the choice disappears from the case's term
  let mut out ← found.get
  if fuel > 0 then
    for c in e.getUsedConstants do
      if isAuxLemmaName c && (← findDeclarationRanges? c).isNone then
        if let some v := ((← getEnv).find? c).bind (·.value? (allowOpaque := true)) then
          out := out ++ (← choicesInGo (fuel - 1) v)
  return out.eraseDups

def choicesIn (e : Expr) : MetaM (List Name) := choicesInGo 3 e

def shortOf (n : Name) : String :=
  match n with
  | .str p _ => if isEqnLemma n && !p.isAnonymous then s!"unfold {p.componentsRev.head?.getD p}" else
      ".".intercalate ((n.components.drop (n.components.length - 2)).map toString)
  | _ => n.toString

/-- The machinery of automation (`Lean.Grind.…`, `Int.Linear.…`): never what a case "uses". -/
def isMachinery (n : Name) : Bool :=
  n.getRoot == `Lean || n.components.contains `Linear || n.components.contains `Omega



def destructHeads : List Name := [``Exists, ``And, ``Subtype, ``Sigma, ``PSigma, ``Prod, ``PProd, ``Iff]

/-- `cases h` that only takes `h` apart (∃, ∧, a structure): no choice involved. -/
def isDestructuring (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) (target : String) : IO Bool := do
  ({ ci with mctx := mctx }).runMetaM {} do g.withContext do
    let some d := (← getLCtx).findFromUserName? target.toName | return false
    let ty ← whnfR (← instantiateMVars d.type)
    let some r := ty.getAppFn.constName? | return false
    if destructHeads.contains r then return true
    let .inductInfo ii ← getConstInfo r | return false
    return ii.ctors.length == 1 && ii.numIndices == 0

/-- `apply C` / `exact C …` where `C` is the only constructor that fits the goal. -/
def isForcedConstructor (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) (ident : String) : IO Bool := do
  ({ ci with mctx := mctx }).runMetaM {} do g.withContext do
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    let some r := tgt.getAppFn.constName? | return false
    let .inductInfo ii ← getConstInfo r | return false
    let last := (ident.splitOn ".").getLast!
    unless ii.ctors.any (fun c => c.toString.endsWith ("." ++ last) || c.toString == ident) do return false
    let mut fits := 0
    for c in ii.ctors do
      let ok ← withCurrHeartbeats <| withoutModifyingState do
        try let _ ← g.apply (← mkConstWithFreshMVarLevels c); pure true
        catch _ => pure false
      if ok then fits := fits + 1
    return fits == 1

/-- Named hypotheses of an indexed inductive predicate: candidates for one-step inversion. -/
def inversionTargets (g : MVarId) : MetaM (List Name) := g.withContext do
  let mut out := []
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName.hasMacroScopes then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some r := ty.getAppFn.constName? | continue
    let .inductInfo ii ← getConstInfo r | continue
    if ii.numIndices > 0 && (← isProp ty) then out := d.userName :: out
  return out

/-- Every constant the elaborator resolved in the file, with where it was written. -/
def resolvedConsts (r : FileResult) : Array (String.Pos.Raw × Name) := r.trees.foldl (init := #[]) fun acc t =>
  t.foldInfo (init := acc) fun _ info acc =>
    match info with
    | .ofTermInfo ti =>
      -- a macro's output carries the call's position, but it was not written there
      if !(isOriginal ti.stx) then acc else
      match ti.expr.getAppFn.constName?, ti.stx.getPos? with
      | some c, some p => acc.push (p, c)
      | _, _ => acc
    | _ => acc

/-- A recursor, or a definition of the file that is one under another name
    (`abbrev ind := @List.rec`). -/
def recursorLike (env : Environment) (c : Name) : Bool :=
  isRecursorName c ||
  match env.find? c with
  | some (.defnInfo d) => !(isMatcherCore env c) && (env.getModuleIdxFor? c).isNone &&
      (match (stripLams d.value).getAppFn.constName? with
       | some (.str p "brecOn") => let _ := p; false
       | some (.str p "binductionOn") => let _ := p; false
       | some h => isRecursorName h
       | none => false)
  | _ => false

/-- Does `e` use one of `lemmas`, looking inside the auxiliary proofs Lean abstracted out of it? -/
partial def usesLemma (lemmas : Std.HashSet Name) (e : Expr) (fuel : Nat := 6) : MetaM Bool := do
  for c in e.getUsedConstants do
    if lemmas.contains c then return true
    if fuel > 0 && isAuxLemmaName c && (← findDeclarationRanges? c).isNone then
      if let some v := ((← getEnv).find? c).bind (·.value? (allowOpaque := true)) then
        if ← usesLemma lemmas v (fuel - 1) then return true
  return false

/-- Does an instance's own body carry a proof: an `isTrue`/`isFalse` answer anywhere, a case
    analysis (a recursor), or a lemma? Looks inside the auxiliary proofs Lean abstracted out of it.
    A derived instance only calls its decision function, so it carries none. -/
partial def holdsProof (lemmas : Std.HashSet Name) (e : Expr) (fuel : Nat := 6) : MetaM Bool := do
  for c in e.getUsedConstants do
    if lemmas.contains c || c == ``Decidable.isTrue || c == ``Decidable.isFalse || isRecursorName c then return true
    if fuel > 0 && isAuxLemmaName c && (← findDeclarationRanges? c).isNone then
      if let some v := ((← getEnv).find? c).bind (·.value? (allowOpaque := true)) then
        if ← holdsProof lemmas v (fuel - 1) then return true
  return false

/-- The toolbox's view of the project, shared by the report, `--grade` and the editor: which
    project constants are lemmas in some guise (erased from its simp set, forbidden in its
    proofs), and which were written by hand. A lemma Lean generates (`C.injEq`, `f.eq_1`) has no
    source range and states what the definitions say: routine. A hand-written declaration counts
    whatever its name looks like (`_aux`, `h.eq_1`, `h.proof_1`). Returns the hand-written set. -/
def initToolbox (r : FileResult) : IO (Std.HashSet Name) := do
  let ctx0 : Core.Context := { fileName := "", fileMap := r.fileMap }
  let ((erase, forbidden, writtenSet), _) ← (MetaM.run' (do
      let mut erase : List Name := []
      let mut forb : Std.HashSet Name := {}
      let mut wr : Std.HashSet Name := {}
      let mut insts : List (Name × DefinitionVal) := []
      for (n, c) in projectConsts r.env do
        let written := (← findDeclarationRanges? n).isSome
        if !written && n.isInternal && !isPrivateName n then continue
        -- a lemma meta code added has no range but an ordinary name: still a lemma
        let lemmaLike := written || ((c matches .thmInfo _) && !isGeneratedName n)
        if lemmaLike then wr := wr.insert n
        match c with
        | .thmInfo _ => if lemmaLike then erase := n :: erase; forb := forb.insert n
        | .opaqueInfo o =>
          if ← (try isProp o.type catch _ => pure false) then erase := n :: erase; forb := forb.insert n
        | .ctorInfo _ => if ← (try isProp c.type catch _ => pure false) then erase := n :: erase
        | .defnInfo d =>
          if ← isInstance n then insts := (n, d) :: insts
          else if written && !(isGeneratedDef (← getEnv) n) then
            if ← (try isProp d.type catch _ => pure false) then
              erase := n :: erase; forb := forb.insert n
        | _ => pure ()
      -- an instance that holds a proof: of a `Prop` class, an `isTrue` answer, or built from a lemma
      for (n, d) in insts do
        if answersByProof d.value || (← (try isProp d.type catch _ => pure false)) ||
            (← holdsProof forb d.value) then
          forb := forb.insert n
      return (erase, forb, wr))).toIO ctx0 { env := r.env }
  toolboxErase.set erase
  toolboxForbidden.set forbidden
  toolboxParseEnv.set (some r.headerEnv)
  toolboxAliases.set {}
  return writtenSet

def analyze (r : FileResult) : IO (Array Step) := do
  -- definitions the routine may unfold: the whole project, not only this file
  let projSet : Std.HashSet Name := (projectConsts r.env).foldl (init := {}) fun acc (n, _) => acc.insert n
  let writtenSet ← initToolbox r
  let forbidden ← toolboxForbidden.get
  -- tactics the project itself defines (macros): what they do is not visible at the step
  let tacticCat := (Parser.parserExtension.getState r.env).categories.find? `tactic
  let userTacticKind (k : Name) : Bool :=
    projSet.contains k && ((tacticCat.map (·.kinds.contains k)).getD false)
  let localDefs := (projectConsts r.env).filterMap fun (n, c) =>
    if c matches .defnInfo _ then some n else none
  let infos := tacticInfos r.trees
  -- goal ancestry
  let mut parent : Std.HashMap MVarId MVarId := {}
  for (_, ti) in infos do
    if let some g := ti.goalsBefore.head? then
      for c in ti.goalsAfter do
        if c != g && !parent.contains c then parent := parent.insert c g
  let mut mechGoals : Std.HashSet MVarId := {}
  let mut out := #[]
  -- every constant the elaborator resolved in the file, with where it was written
  let resolved := resolvedConsts r
  -- pass 1: the author-written steps (a one-liner `a <;> b` is one step)
  let mut chainEnds : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  let mut picked : Array (ContextInfo × TacticInfo × MVarId × String × String.Pos.Raw × String.Pos.Raw) := #[]
  for (ci, ti) in infos do
    if !(isOriginal ti.stx) || !(isStepKind ti.stx.getKind) then continue
    let some g := ti.goalsBefore.head? | continue
    let raw := (ti.stx.reprint.getD "").trimAscii.toString
    let firstLine := ((raw.splitOn "\n").head!.splitOn "--").head!.trimAscii.toString
    if firstLine.startsWith "by" || firstLine.isEmpty then continue
    let some p0 := ti.stx.getPos? | continue
    let p1 := ti.stx.getTailPos?.getD p0
    -- inside a chain the inner tactics are part of it; the same chain run again on another goal
    -- (`case a | b => …`) is judged again
    if chainEnds.any (fun (a, b) => a ≤ p0 && p1 ≤ b && (a, b) != (p0, p1)) then continue
    -- combinators run their inner tactics on every goal: like `<;>`, the whole step is one step.
    -- Read from the syntax tree, so a line break or a comment changes nothing.
    let head := ((atomsOf ti.stx).toList.head?).getD ""
    let combinator := ["repeat", "repeat'", "all_goals", "any_goals", "iterate", "first", "solve"].contains head
    let chain := ti.stx.getKind == ``Lean.Parser.Tactic.«tactic_<;>_»
    if chain || combinator then chainEnds := chainEnds.push (p0, p1)
    let src := if chain || combinator then oneLine raw else firstLine
    picked := picked.push (ci, ti, g, src, p0, p1)
  let freshAll : Std.HashSet MVarId := picked.foldl (init := {}) fun acc (_, ti, _, _, _, _) =>
    ti.goalsAfter.foldl (init := acc) fun acc c => if ti.goalsBefore.contains c then acc else acc.insert c
  -- `case x =>` / `next` / `·` only point at a goal; they do not work on it
  let isMarker (src : String) := ["case", "next", "·", "case'"].contains ((words src).head?.getD "")
  let acted : Std.HashSet MVarId := picked.foldl (init := {}) fun acc (_, _, g, src, _, _) =>
    if isMarker src then acc else acc.insert g
  let unlinked := freshAll.toList.filter (!acted.contains ·)
  -- pass 2
  for (ci, ti, g, src, p0, p1) in picked do
    let hasNested := picked.any fun (_, _, g', _, q0, q1) => g' != g && p0 ≤ q0 && q1 ≤ p1 && (q0, q1) != (p0, p1)
    let pos := r.fileMap.toPosition p0
    -- frontier
    let mut anc := some g
    let mut inherited := false
    for _ in [0:500] do
      match anc with
      | some a => if mechGoals.contains a then inherited := true; break else anc := parent.get? a
      | none => break
    let cB := { ci with mctx := ti.mctxBefore }
    let (used, localNames, invs) ← cB.runMetaM {} do g.withContext do
      let t ← instantiateMVars (← g.getType)
      return (t.getUsedConstants, (← getLCtx).foldl (init := []) (fun acc d => d.userName :: acc),
              ← inversionTargets g)
    -- the frontier and the per-case checks use one and the same toolbox function
    let mech ← if inherited then pure true else
      (try cB.runMetaM {} (toolboxClosesM g localDefs) catch _ => pure false)
    if mech then mechGoals := mechGoals.insert g
    let ws := words src
    let mut role := if mech then Role.mech else roleAbove src localNames
    if role == .decision then
      match ws with
      | kw :: rest =>
        let tgt := if kw == "obtain" then (rest.getLast?.getD "") else (rest.head?.getD "")
        if (kw == "cases" || kw == "rcases" || kw == "obtain") && (← isDestructuring ci ti.mctxBefore g tgt) then
          role := .frame
        if (kw == "apply" || kw == "exact") && (← isForcedConstructor ci ti.mctxBefore g (rest.head?.getD "")) then
          role := .frame
      | [] => pure ()
    let why ← if role == .decision then
        match ws with
        | kw :: tgt :: _ =>
          if kw == "induction" || kw == "cases" then do
            let rel ← relationReasons ci ti.mctxBefore g kw tgt
            if !rel.isEmpty then pure rel
            else if kw == "induction" then inductionReasons ci ti.mctxBefore g else pure []
          else pure []
        | _ => pure []
      else pure []
    let goalBefore ← cB.runMetaM {} do g.withContext do
      toLatex (← instantiateMVars (← g.getType))
    let cA := { ci with mctx := ti.mctxAfter }
    let goalsAfter ← ti.goalsAfter.mapM fun g' => cA.runMetaM {} do g'.withContext do
      toLatex (← instantiateMVars (← g'.getType))
    -- findings: hidden leaps, unnamed hypotheses, holes
    let rawAtoms := atomsOf ti.stx
    let stepAtoms := rawAtoms.map normTac
    -- strong automation spelled with `?` (`exact?`, `apply?`) stays strong
    let rawStrong := rawAtoms.any ["exact?", "apply?"].contains
    let w0 := (stepAtoms.toList.head?).getD ((words src).head?.getD "")
    let freshHere := ti.goalsAfter.filter (!ti.goalsBefore.contains ·)
    let chained := ti.stx.getKind == ``Lean.Parser.Tactic.«tactic_<;>_»
    let multi := ["all_goals", "any_goals", "repeat", "repeat'", "iterate"].contains w0
    let affected := ti.goalsBefore.filter (!ti.goalsAfter.contains ·)
    let self := ci.parentDecl?.getD .anonymous
    -- identifiers written in the step
    let tokens := (String.ofList (src.toList.map fun c =>
        if c.isAlphanum || c == '_' || c == '.' || c == '\'' then c else ' ')).splitOn " " |>.filter (· != "")
    let written := resolved.filter (fun (p, _) => p0 ≤ p && p ≤ p1) |>.map (·.2)
    -- a step that puts a lemma into a hypothesis (`have h := L`, `let`, `obtain ⟨h, -⟩ := ⟨L, _⟩`,
    -- `refine (fun h => ?_) L`, `have h : … := by exact L`): from here on `h` stands for `L`.
    -- Case analysis and `intro` only take apart what is already there.
    if !(["induction", "cases", "match", "case", "next", "·", "intro", "intros", "rintro", "fun_induction"].contains w0) then
      if let some g' := ti.goalsAfter.head? then
        let lemmas ← cB.runMetaM {} (written.filterM fun c => do
          match (← getEnv).find? c with
          | some (.thmInfo _) => pure true
          | some (.ctorInfo cv) => (try isProp cv.type catch _ => pure false)
          | some (.defnInfo d) => pure (forbidden.contains c) <||> (try isProp d.type catch _ => pure false)
          | _ => pure false)
        if !lemmas.isEmpty then
          let beforeIds ← cB.runMetaM {} do g.withContext do return (← getLCtx).getFVarIds
          -- only a hypothesis that is itself a lemma (a `∀` or `→`), not a fact made from one
          let newIds ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} do g'.withContext do
            let mut out := #[]
            for f in (← getLCtx).getFVarIds do
              if beforeIds.contains f then continue
              if containsForall (← instantiateMVars (← f.getType)) then out := out.push f
            return out
          toolboxAliases.modify fun m => newIds.foldl (init := m) fun m f => m.insert f lemmas.toList.eraseDups
    let aliases ← toolboxAliases.get
    -- the lemmas that hypotheses in scope stand for: written, but in an earlier step
    let inScope ← cB.runMetaM {} do g.withContext do
      return (← getLCtx).getFVarIds.foldl (init := ([] : List Name)) fun acc f => acc ++ (aliases.get? f).getD []
    -- written = resolved by the elaborator inside the step (comments and look-alike names do not
    -- count); a generated `f.eq_2` is written when `f` is
    let mentioned (n : Name) :=
      let n := if isEqnLemma n && !writtenSet.contains n then n.getPrefix else n
      written.contains n || inScope.contains n
    let aliasesIn (e : Expr) : List Name :=
      aliases.fold (init := []) fun acc f cs => if e.containsFVar f then acc ++ cs else acc
    let _ := tokens
    let namesInduction := ["induction", "cases", "rcases", "obtain", "match", "fun_induction"].any stepAtoms.contains ||
      written.any (recursorLike r.env)
    let userTactic := !(ti.stx.getKind.toString.startsWith "Lean.") || userTacticKind ti.stx.getKind
    let isOpaque := rawStrong || automationWords.contains w0 || ["try", "exact", "refine", "apply", "solve"].contains w0 ||
      userTactic || stepAtoms.contains "<|>"
    let multiGoal := multi && affected.length ≥ 2
    -- a chain or a combinator is judged on the cases it worked on, even when it leaves goals
    -- `case a | b => tac` runs one tactic on several cases: judge the runs together, like `all_goals`
    let group := picked.filter fun (_, _, _, _, q0, q1) => (q0, q1) == (p0, p1)
    let inGroup := group.size ≥ 2
    let leader := inGroup && ((group[0]?.map (·.2.2.1)) == some g)
    let closes := !inGroup && !hasNested &&
      ((chained && !mech) || multiGoal || (!mech && freshHere.isEmpty && isOpaque))
    let mut hidden : List (String × List String) := []
    let simpFamily := ["simp", "simp_all", "simpa", "dsimp"].contains w0
    let silentSimp := simpFamily && !mech && !hasNested && !freshHere.isEmpty && !chained
    -- the goals the first tactic of a chain really left (from the info tree, not a re-run)
    let headCases : List MVarId := if !chained then [] else
      let hs := chainHead ti.stx
      match infos.find? (fun (_, t) => t.stx.getPos? == hs.getPos? && t.stx.getKind == hs.getKind && isOriginal t.stx) with
      | some (_, t) => t.goalsAfter.filter (!t.goalsBefore.contains ·)
      | none => []
    if closes || silentSimp then
      -- the part that runs on every case, read from the syntax tree: the right-hand sides of
      -- `<;>`, or what follows `all_goals` & co.
      let bodies : List Syntax := if chained then chainBodies ti.stx
        else if multi then ti.stx.getArgs.toList.drop 1 else [ti.stx]
      let bodyIdents : List Name := (bodies.foldl (init := #[]) fun acc b => acc ++ identsOf b).toList
      let (thms, ctors, recs, branches, caseInfo, forcedAll, allShown) ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} do
        let pf ← instantiateMVars (.mvar g)
        let keep (c : Name) := projSet.contains c || choiceCtors.contains c || c == ``And.intro
        let (ts, cs) ← proofConsts pf self forbidden.contains
        let ts := ts ++ (aliasesIn pf).filter (!ts.contains ·)
        -- what a case "uses", as shown: project lemmas, constructors of a predicate, choices, and
        -- names written in the step (not the inside of `omega` or `grind`)
        let keepUse (c : Name) : MetaM Bool := do
          if writtenSet.contains c || choiceCtors.contains c || mentioned c then return true
          match (← getEnv).find? c with
          | some (.ctorInfo cv) => (try isProp cv.type catch _ => pure false)
          | _ => return false
        let cs := cs.filter keep
        let bs ← branchesOf pf
        let mut bcs : List (String × List String) := []
        -- per case: is it forced (no lemma, no constructor choice), and did this step close it?
        let mut info : List (String × Bool × Bool × Bool) := []
        -- the real cases: the goals the first tactic of a chain left, or the goals a combinator
        -- worked on, each read off its own term
        let caseGoals := if chained then headCases else if multi then affected else []
        let tags := uniqTags (← caseGoals.mapM fun (c : MVarId) => return caseTag (← c.getDecl).userName)
        for (c, tag) in caseGoals.zip tags do
          let t ← instantiateMVars (.mvar c)
          let (t', cc) ← proofConsts t self forbidden.contains
          let t' := t' ++ (aliasesIn t).filter (!t'.contains ·)
          let shown ← ((t' ++ cc.filter keep).filter (!isMachinery ·)).filterM keepUse
          bcs := bcs ++ [(tag, (shown.map shortOf).eraseDups)]
          let ch ← c.withContext (choicesIn t)
          -- a hypothesis the shared body names but this case does not use: which hypothesis
          -- serves which case is a choice (`first | exact hp _ h | exact hq _ h`)
          let lctx := (← c.getDecl).lctx
          let unusedLocal := bodyIdents.any fun x =>
            match lctx.findFromUserName? x with
            | some d => !d.isImplementationDetail && !t.containsFVar d.fvarId
            | none => false
          info := info ++ [(tag, t'.isEmpty && ch.isEmpty && !unusedLocal, !t.hasExprMVar,
                            t'.any writtenSet.contains || !ch.isEmpty)]
        for (n, m) in bs do
          let (t, c) ← proofConsts m self forbidden.contains
          let shown ← ((t ++ c.filter keep).filter (!isMachinery ·)).filterM keepUse
          bcs := bcs ++ [(n, (shown.map shortOf).eraseDups)]
        let forcedAll := ts.isEmpty && (← g.withContext (choicesIn pf)).isEmpty
        let allShown ← ((ts ++ cs).filter (!isMachinery ·)).filterM keepUse
        return (ts, cs, pf.getUsedConstants.toList.filter isRecursorName, bcs, info, forcedAll, allShown)
      let hiddenThms := thms.filter fun c => writtenSet.contains c && !mentioned c
      let hiddenRecs := if namesInduction then [] else recs
      let bodyAtoms := (bodies.foldl (init := #[]) fun acc b => acc ++ atomsOf b).map normTac
      let bodyKinds := bodies.foldl (init := #[]) fun acc b => acc ++ kindsOf b
      let bodyWords := (bodyAtoms.toList.filter (· != "(")).filter (· != ")")
      -- one named step applied alike to every case is a written block; a search is not
      let alternatives := ["first", "solve", "<|>"].any bodyAtoms.contains
      let userBody := bodyKinds.any userTacticKind
      let searching := alternatives || userBody ||
        ["try", "repeat", "repeat'", "iterate", "all_goals", "any_goals", "constructor"].any bodyAtoms.contains ||
        (automationWords ++ strongWords).contains ((bodyWords.head?).getD "")
      let opens ← if silentSimp then pure none
        else if chained then openBranches ci ti.mctxBefore g (chainHead ti.stx) localDefs
        else if multi then
          some <$> openAmong ci ti.mctxBefore (ti.goalsBefore.filter (!ti.goalsAfter.contains ·)) localDefs
        else pure none
      -- only the cases the toolbox cannot close need a reader: the routine ones are left out
      let openCases : List (String × List String) := match opens with
        | some os => (branches : List (String × List String)).filter fun b => os.contains b.1
        | none => branches
      -- the lemmas written in the step: when every case's proof uses all of them, the choice
      -- is the same visible one in every case (`constructor <;> simp [sum_append]`)
      let writtenThms := (thms.filter fun c => mentioned c && !plumbing.contains c && !isEqnLemma c).map shortOf
      -- `--lemma-rule open`: only the cases the toolbox cannot close must use them (alternatives
      -- to choose from stay a choice even for one open case)
      let openRule ← lemmaRuleOpen.get
      let caseUses : List (List String) :=
        (if openRule then openCases else (branches : List (String × List String))).map (·.2)
      let namedAlike := !(openRule && alternatives) && !writtenThms.isEmpty && !caseUses.isEmpty &&
        caseUses.all (fun us => writtenThms.all us.contains) && hiddenThms.isEmpty && !strongWords.contains ((bodyWords.head?).getD "")
      -- whatever the tactic is called: when the cases the toolbox cannot close use different
      -- things, the step chose per case (`induction h <;> apply_assumption` with the constructors at hand)
      let sorted (us : List String) : List String := (us.toArray.qsort (· < ·)).toList
      let openUses := openCases.map (·.2)
      let usesDiffer := openUses.length ≥ 2 && openUses.any (!·.isEmpty) && (openUses.map sorted).eraseDups.length ≥ 2
      let uniform := ((!searching && hiddenThms.isEmpty) || namedAlike) && !usesDiffer
      -- when nothing meaningful is left to name, name the case analysis the step did
      let all : List String := if allShown.isEmpty then (recs.map shortOf).eraseDups else (allShown.map shortOf).eraseDups
      let forcedOnly (us : List String) : Bool :=
        !us.isEmpty && us.all fun u => (ctors.map shortOf).contains u && !(choiceCtors.map shortOf).contains u
      let infoOf (o : String) := (caseInfo : List (String × Bool × Bool × Bool)).find? (·.1 == o)
      match opens with
      | some os =>
        if !os.isEmpty && !uniform then
          let cases := os.map fun (o : String) =>
            (o, (((branches : List (String × List String)).find? (fun b => b.1 == o)).map (·.2)).getD all)
          -- a case the step only began (later steps finish it) hides a choice when the step
          -- chose among alternatives there
          -- automation beyond the toolbox on a case the toolbox cannot close: the reader cannot
          -- redo it, whatever it used (the same rule as for a single goal)
          let strongBody := strongWords.contains ((bodyWords.head?).getD "")
          hidden := cases.filter fun (o, us) =>
            strongBody ||
            match infoOf o with
            | some (_, forced, closedHere, projUse) => !forced && (closedHere || alternatives || projUse)
            | none => !forcedOnly us
      | none =>
        if strongWords.contains w0 || rawStrong then
          hidden := [("—", all)]   -- beyond the toolbox: the reader cannot redo it
        else if (w0 == "first" || w0 == "solve" || stepAtoms.contains "<|>" || userTactic) && !forcedAll then
          hidden := [("—", all)]   -- which alternative applies is the hidden choice
        else if !(hiddenThms.isEmpty && hiddenRecs.isEmpty) then
          hidden := [("—", (hiddenThms ++ hiddenRecs).map shortOf)]
    if leader then
      let atoms := (atomsOf ti.stx).map normTac
      let alternatives := ["first", "solve", "<|>"].any atoms.contains
      let headW := ((atoms.toList.filter (· != "(")).head?).getD ""
      let searching := alternatives || (kindsOf ti.stx).any userTacticKind ||
        ["try", "repeat", "repeat'", "iterate", "all_goals", "any_goals", "constructor"].any atoms.contains ||
        (automationWords ++ strongWords).contains headW
      let strong := strongWords.contains headW
      -- each run: is its case routine, which lemmas did it use, did it choose, did it close the case?
      let mut runs : List (String × Bool × List Name × Bool × Bool × List String) := []
      let tags := uniqTags (← group.toList.mapM fun (ci', ti', g', _, _, _) =>
        ({ ci' with mctx := ti'.mctxBefore }).runMetaM {} do return caseTag (← g'.getDecl).userName)
      for ((ci', ti', g', _, _, _), tag) in group.toList.zip tags do
        let routine ← (try ({ ci' with mctx := ti'.mctxBefore }).runMetaM {} (toolboxClosesM g' localDefs) catch _ => pure false)
        let (ts', forced, closedHere, shown) ← ({ ci' with mctx := ti'.mctxAfter }).runMetaM {} do
          let t ← instantiateMVars (.mvar g')
          let (t', cc) ← proofConsts t self forbidden.contains
          let t' := t' ++ (aliasesIn t).filter (!t'.contains ·)
          let ch ← g'.withContext (choicesIn t)
          let keepU (c : Name) : MetaM Bool := do
            if writtenSet.contains c || choiceCtors.contains c || mentioned c then return true
            match (← getEnv).find? c with
            | some (.ctorInfo cv) => (try isProp cv.type catch _ => pure false)
            | _ => return false
          let shown ← ((t' ++ cc).filter (!isMachinery ·)).filterM keepU
          return (t', t'.isEmpty && ch.isEmpty, !t.hasExprMVar, (shown.map shortOf).eraseDups)
        runs := runs ++ [(tag, routine, ts', forced, closedHere, shown)]
      let openRuns := runs.filter fun r => !r.2.1      -- the routine runs need no reader
      let openRule ← lemmaRuleOpen.get
      let judged := if openRule then openRuns else runs
      let written' := (judged.foldl (init := ([] : List Name)) fun acc r => acc ++ r.2.2.1).filter fun c =>
        mentioned c && !plumbing.contains c && !isEqnLemma c
      let namedAlike := !(openRule && alternatives) && !written'.isEmpty && !strong &&
        judged.all fun r => written'.all r.2.2.1.contains
      let shownOf (r : String × Bool × List Name × Bool × Bool × List String) : List String :=
        (r.2.2.2.2.2.toArray.qsort (· < ·)).toList
      let usesDiffer := openRuns.length ≥ 2 && openRuns.any (fun r => !r.2.2.2.2.2.isEmpty) &&
        (openRuns.map shownOf).eraseDups.length ≥ 2
      if (searching && !namedAlike) || usesDiffer then
        hidden := (runs.filter fun (_, routine, _, forced, closedHere, _) =>
            !routine && (strong || (!forced && (closedHere || alternatives)))).map fun (tag, _, _, _, _, shown) => (tag, shown)
    if w0 == "constructor" && !mech && hidden.isEmpty then
      let ch ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} do g.withContext do
        choicesIn (← instantiateMVars (.mvar g))
      if !ch.isEmpty then hidden := [("—", ch.map shortOf)]   -- which constructor: the first that fits
    let leap := !hidden.isEmpty
    let leapSize := hidden.length
    -- names matter only where thinking goes on: `intros` before a part that is not routine,
    -- or `‹_›` inside a step that is not routine
    let bareIntro := ["intros", "intro", "rintro"].contains w0 && ((words src).drop 1).all (· == "_")
    -- `‹_›` and `(by assumption)` written inside this step (not inside a nested step)
    let nestedRanges := picked.filterMap fun (_, _, _, s', q0, q1) =>
      if (q0, q1) != (p0, p1) && p0 ≤ q0 && q1 ≤ p1 && s' != "assumption" then some (q0, q1) else none
    let anon := infos.filter fun (_, t) =>
      t.stx.getKind == ``Lean.Parser.Tactic.assumption &&
      (match t.stx.getPos? with
       | some q => p0 ≤ q && q ≤ p1 && q != p0 && !(nestedRanges.any fun (a, b) => a ≤ q && q ≤ b)
       | none => false)
    let unnamed ← if bareIntro then
        match ti.goalsAfter.head? with
        | some g' => do
          let ok ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} (toolboxClosesM g' localDefs)
          pure !ok
        | none => pure false
      else if !anon.isEmpty then
        if mech || leap then pure false else do
        -- an anonymous hypothesis is a hidden choice only when several hypotheses fit the type
        -- Lean was looking for at that point
        let mut amb := false
        for (ci', t') in anon do
          if let some g' := t'.goalsBefore.head? then
            let n ← try ({ ci' with mctx := t'.mctxBefore }).runMetaM {} do g'.withContext do
                let ty ← instantiateMVars (← g'.getType)
                -- two hypotheses of the very same proposition leave nothing to choose
                let mut fits : Array Expr := #[]
                for d in ← getLCtx do
                  if d.isImplementationDetail then continue
                  if ← withoutModifyingState (isDefEq d.type ty) then
                    let t ← instantiateMVars d.type
                    if !fits.contains t then fits := fits.push t
                return fits.size
              catch _ => pure 0
            if n ≥ 2 then amb := true
        pure amb
      else pure false
    -- a hole: `sorry`, or any axiom beyond the standard three in what this very step built
    let axHole ← if hasNested then pure false else
      ({ ci with mctx := ti.mctxAfter }).runMetaM {} do
        let pf ← instantiateMVars (.mvar g)
        let env ← getEnv
        return pf.getUsedConstants.any fun c =>
          (env.find? c matches some (.axiomInfo _)) && ![``propext, ``Classical.choice, ``Quot.sound].contains c
    let hole := w0 == "sorry" || w0 == "admit" || stepAtoms.contains "native_decide" || axHole
    -- an `exact`/`refine` whose written term spells out a recursor or a `match`: a term proof
    -- an explicit `match` shows every case on the page: not a recursor term
    let termStep := ["exact", "refine", "refine'"].contains w0 && written.any (recursorLike r.env)
    -- a `have` whose claim the toolbox proves is bookkeeping, not a decision
    if role == .decision && w0 == "have" then
      if let some g' := ti.goalsAfter.head? then
        let beforeIds ← cB.runMetaM {} do g.withContext do return (← getLCtx).getFVarIds
        let claims ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} do g'.withContext do
          let mut out := #[]
          for d in ← getLCtx do
            if !beforeIds.contains d.fvarId && !d.isImplementationDetail then
              let ty ← instantiateMVars d.type
              if ← isProp ty then out := out.push ty
          return out
        if !claims.isEmpty then
          let mut all := true
          for ty in claims do
            if !(← toolboxClosesType ci ti.mctxBefore g ty localDefs) then all := false
          if all then role := .frame
    let tag := ((ti.mctxBefore.findDecl? g).map (·.userName.toString)).getD ""
    let witness ← ({ ci with mctx := ti.mctxAfter }).runMetaM {} do g.withContext do
      let tgt ← whnfR (← instantiateMVars (← g.getType))
      let pf ← instantiateMVars (.mvar g)
      if tgt.isAppOfArity ``Exists 2 && pf.isAppOfArity ``Exists.intro 4 then
        let x := match tgt.appArg! with | .lam n .. => n | _ => `x
        return s!"{texName x "mathit"} := {← toLatex pf.getAppArgs[2]!}"
      return ""
    let hypsBefore ← hypsOf ci ti.mctxBefore g
    let hypsAfter ← match ti.goalsAfter.head? with
      | some g' => hypsOf ci ti.mctxAfter g'
      | none => pure []
    let fresh := (ti.goalsAfter.filter (!ti.goalsBefore.contains ·)).map (·.name.toString)
    out := out.push { decl := ci.parentDecl?.getD .anonymous, line := pos.line,
                      col := pos.column, src, role, why, goalBefore, goalsAfter,
                      gid := g.name.toString, fresh, p0 := p0.byteIdx, p1 := p1.byteIdx,
                      tag, hypsBefore, hypsAfter,
                      freshTags := (ti.goalsAfter.filter (!ti.goalsBefore.contains ·)).map fun c =>
                        ((ti.mctxAfter.findDecl? c).map (·.userName.toString)).getD "",
                      witness, leap, leapSize, hidden, unnamed, hole, termStep, extraRoutine := mech && inherited,
                      aliasOf := if freshAll.contains g then "" else findAlias ti.mctxBefore g unlinked }
  return out

end BeautiProof
