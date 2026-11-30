import Lean

/-! Lean expressions to LaTeX, for the rendered report. -/

open Lean Meta

namespace BeautiProof

def texEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    acc ++ match c with
    | '_' => "\\_" | '✝' => "" | '{' => "\\{" | '}' => "\\}"
    | '#' => "\\#" | '$' => "\\$" | '%' => "\\%" | '&' => "\\&" | c => c.toString

def texName (n : Name) (style : String) : String :=
  let s := match n.eraseMacroScopes with
    | .str _ s => s
    | n => n.toString
  let s := texEscape s
  if s.length == 1 then s else s!"\\{style}\{{s}}"

/-- (constant, arity, symbol): the last two arguments are the operands. -/
def binOps : List (Name × Nat × String) := [
  (``Eq, 3, "="), (``Ne, 3, "\\neq"), (``LE.le, 4, "\\le"), (``LT.lt, 4, "<"),
  (``GE.ge, 4, "\\ge"), (``GT.gt, 4, ">"), (``HAdd.hAdd, 6, "+"), (``HSub.hSub, 6, "-"),
  (``HMul.hMul, 6, "\\cdot"), (``HDiv.hDiv, 6, "/"), (``HMod.hMod, 6, "\\bmod"),
  (``HAppend.hAppend, 6, "\\mathbin{+\\!\\!+}"), (``And, 2, "\\land"), (``Or, 2, "\\lor"),
  (``Iff, 2, "\\iff"), (``List.cons, 3, "::"), (``Membership.mem, 5, "\\ni")]

def isAtomic (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .const .. | .lit _ | .sort _ => true
  | e => e.isAppOfArity ``OfNat.ofNat 3

/-- Infix or binder forms: need parentheses when they appear as an operand. -/
def isLoose (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE .. | .lam .. | .letE .. => true
  | e =>
    e.isAppOfArity ``Not 1 || e.isAppOfArity ``Exists 2 ||
    binOps.any fun (op, ar, _) => e.isAppOfArity op ar

mutual
  partial def toLatex (e : Expr) : MetaM String := do
    match e.consumeMData with
    | .fvar fv => return texName (← fv.getDecl).userName "mathit"
    | .const n _ =>
      if n == ``True then return "\\top"
      else if n == ``False then return "\\bot"
      else if n == ``List.nil then return "[\\,]"
      else return texName n "mathsf"
    | .lit (.natVal v) => return toString v
    | .lit (.strVal s) => return s!"\\text\{\"{texEscape s}\"}"
    | .sort l => return if l.isZero then "\\mathrm{Prop}" else "\\mathrm{Type}"
    | .forallE n t b bi =>
      if !b.hasLooseBVars then
        return s!"{← operand t} \\to {← toLatex b}"
      else
        withLocalDecl n bi t fun x => do
          let body ← toLatex (b.instantiate1 x)
          -- group `∀ x, ∀ y, P` as `∀ x y, P`
          let body := if body.startsWith "\\forall " then body.drop 8 |>.toString else ",\\ " ++ body
          return s!"\\forall {texName n "mathit"}" ++ (if body.startsWith ",\\ " then body else "\\ " ++ body)
    | .lam n t b bi =>
      withLocalDecl n bi t fun x => do
        return s!"\\lambda {texName n "mathit"}.\\ {← toLatex (b.instantiate1 x)}"
    | .proj _ i s => return s!"{← paren s}.{i + 1}"
    | .letE n _ v b _ =>
      return s!"\\mathrm\{let}\\ {texName n "mathit"} := {← toLatex v};\\ {← toLatex (b.instantiate1 v)}"
    | e@(.app ..) => appLatex e
    | _ => return "?"

  partial def paren (e : Expr) : MetaM String := do
    let s ← toLatex e
    return if isAtomic e then s else s!"({s})"

  /-- Operand of an infix symbol: applications need no parentheses. -/
  partial def operand (e : Expr) : MetaM String := do
    let s ← toLatex e
    return if isLoose e then s!"({s})" else s

  partial def appLatex (e : Expr) : MetaM String := do
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const n _ := f then
      if n == ``OfNat.ofNat && args.size == 3 then return ← toLatex args[1]!
      if n == ``EmptyCollection.emptyCollection then return "\\emptyset"
      if n == ``Not && args.size == 1 then return s!"\\lnot {← paren args[0]!}"
      if n == ``Exists && args.size == 2 then
        if let .lam x t b bi := args[1]! then
          return ← withLocalDecl x bi t fun v => do
            return s!"\\exists {texName x "mathit"},\\ {← toLatex (b.instantiate1 v)}"
      for (op, ar, sym) in binOps do
        if n == op && args.size == ar then
          return s!"{← operand args[ar - 2]!} {sym} {← operand args[ar - 1]!}"
    let finfo ← getFunInfoNArgs f args.size
    let mut parts := #[]
    for h : i in [0:args.size] do
      let explicit := match finfo.paramInfo[i]? with
        | some p => p.binderInfo.isExplicit
        | none => true
      if explicit then parts := parts.push (← paren args[i])
    let head ← if isAtomic f then toLatex f else paren f
    return if parts.isEmpty then head else head ++ "\\," ++ "\\,".intercalate parts.toList
end

end BeautiProof
