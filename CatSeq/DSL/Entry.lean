import CatSeq.Analysis.Control
import CatSeq.DSL.MonadProgram

namespace CatSeq
open RTMQ.Spec RTMQ.IR Source

def wordOp (op : LocalOp r) : Builder r Γ Unit := UserOp.emit (.word op)

def wordVar (board : BoardId r) (name : String) (initial : Word := 0) : Builder r Γ (Cell r) := do
  let cell := {board, name : Cell r}
  wordOp (.declare cell initial)
  return cell

def Source.Cell.set (dst : Cell r) (value : Word) : Builder r Γ Unit := wordOp (.assign dst value)
def Source.Cell.binary (dst : Cell r) (op : AluOp) (x : Cell r) (y : WordInput r) : Builder r Γ Unit :=
  wordOp (.binary dst op x y)
def Source.Cell.readClock (dst : Cell r) : Builder r Γ Unit := wordOp (.clock dst)

def Source.Cell.read (src : Cell r) : Builder r Γ (Expr Γ .word) :=
  Build.capture src.board fun id => .external (.word (.capture id src)) 0 (cellUse src .read)

def Source.Cell.store (dst : Cell r) (value : Expr Γ .word) : Builder r Γ Unit :=
  match value with
  | .result id => wordOp (.restore dst id)
  | .lit v => dst.set v
  | _ => Build.fail "entry store requires a literal or captured word"

def ifRT (test : Condition r Γ) (yes no : Build r Γ E Unit)
    (join : JoinPolicy := .fixed) := Build.branch test yes no join

/-- Wait for one edge or one stable, sequenced mailbox frame. The third
continuation handles invalid evidence. All three paths restart at the cut. -/
def selectEvent (generation : Cell r) (edge message : EventSource r)
    (onEdge onMessage onConflict : Builder r Γ Unit) : Builder r Γ Unit := ⟨fun ctx => do
  let .edge pin rising none := edge | throw "awaitAny expects a GPIO edge"
  let .message box := message | throw "awaitAny expects a mailbox"
  -- Position queries see one cut on every path. This prefix is used
  -- only for reconstruction, never emitted as a second wait.
  let arm := {ctx with rebuild := ctx.rebuild ∘ Block.seq (.emit (.sync edge))}
  let (_,a) ← onEdge.fromContext arm.left
  let (_,b) ← onMessage.fromContext arm.right.left
  let (_,c) ← onConflict.fromContext arm.right.right
  return ((),.select ⟨pin,rising,box,generation⟩ a b c)⟩

scoped syntax "awaitAny" term:max "|" term "=>" doSeq "|" term "=>" doSeq
  "|" &"conflict" "=>" doSeq : doElem

scoped macro_rules
  | `(doElem| awaitAny $gen | $edge => $a:doSeq | $msg => $b:doSeq | conflict => $c:doSeq) =>
    `(doElem| CatSeq.selectEvent $gen $edge $msg (do $a) (do $b) (do $c))

def forRT (count : Nat) (body : Builder r Γ Unit)
    (period : Option Duration := none) : Builder r Γ Unit :=
  Build.loop (.counted count) body period

def whileRT (test : Condition r Γ) (body : Build r Γ E Unit) :=
  Build.loop (.whileTrue test) body

def foreverRT (body : Build r Γ E Unit) := Build.loop .forever body

def haltRT : Builder r Γ Unit := Build.add (.emit .halt)

def DA8Out.load (ch : DA8Out r) (value : Expr Γ .dac) : Build r Γ E Unit :=
  Build.add (.emit (.loadDA8 ch value))

/-- Stage a burst under inactive /LDAC and commit at the new cursor.
    The delay includes loading and SPI drain. The first bank falls at
    the deadline. Further banks follow in ascending order. Selected
    lines finish high, so subsequent raw loads only stage data. -/
def DA8Out.commitAfter (delay : Duration) (writes : List (DA8Out r × Expr Γ .dac)) :
    Build r Γ E Unit := do
  wait delay
  Build.add (.emit (.commitDA8 writes))

def callInto (callee : Callable r ps ts) (args : Tuple (EntryOperand r) (inputTypes ps))
    (results : Tuple (EntryOperand r) ts) : Builder r Γ Unit :=
  MonadProgram.invoke (.register callee args results)

end CatSeq
