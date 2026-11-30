import Lean

/-! Elaborate a Lean file and keep what the analyzer needs:
the final environment, the info trees, and the messages. -/

open Lean Elab

namespace BeautiProof

structure FileResult where
  env      : Environment
  /-- The environment right after the imports: the file's own constants are replayed into it. -/
  headerEnv : Environment
  trees    : Array InfoTree
  messages : MessageLog
  fileMap  : FileMap

def elabFile (path : System.FilePath) : IO FileResult := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (trustLevel := 1024)
  let cmdState := { Command.mkState env messages {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  return { env := s.commandState.env
           headerEnv := env
           trees := s.commandState.infoState.trees.toArray
           messages := s.commandState.messages
           fileMap := inputCtx.fileMap }

/-- Modules that are the language and its library, not the user's project. -/
def libraryRoots : List String := ["Init", "Std", "Lean", "Lake"]

/-- Constants of the user's project: this file and every imported module outside the
    library. Definitions in other files of a homework count as the student's own. -/
def projectConsts (env : Environment) : List (Name × ConstantInfo) := Id.run do
  let mut out := env.constants.map₂.toList
  for (n, c) in env.constants.map₁.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    if libraryRoots.contains (m.getRoot.toString) then continue
    out := (n, c) :: out
  return out

/-- Number of nodes in an expression, counted as a tree. -/
partial def exprSize : Expr → Nat
  | .app f a => exprSize f + exprSize a + 1
  | .lam _ t b _ | .forallE _ t b _ => exprSize t + exprSize b + 1
  | .letE _ t v b _ => exprSize t + exprSize v + exprSize b + 1
  | .mdata _ e | .proj _ _ e => exprSize e + 1
  | _ => 1

def tacticInfos (trees : Array InfoTree) : Array (ContextInfo × TacticInfo) :=
  trees.foldl (init := #[]) fun acc t =>
    t.foldInfo (init := acc) fun ci info acc =>
      match info with
      | .ofTacticInfo ti => acc.push (ci, ti)
      | _ => acc

end BeautiProof
