import CatSeq.DSL.Builder

namespace CatSeq
open RTMQ.IR Source Template

/-- Points use the empty instance of the same scoped program. -/
abbrev ProgramM (r : Rig) := Builder r (arguments [])

class MonadProgram (r : outParam Rig) (m : Type → Type) extends MonadDevice r Ty.Value m where
  scope : Scope
  invoke : Invocation r scope → m Unit

abbrev Sequence (r : Rig) (α : Type := Unit) :=
  ∀ {m : Type → Type} [MonadProgram r m], m α

instance [MonadProgram r m] : MonadProgram r (ReaderT ρ m) where
  scope := MonadProgram.scope (m := m)
  invoke c := fun _ => MonadProgram.invoke c

instance [MonadProgram r m] : MonadProgram r (ExceptT ε m) where
  scope := MonadProgram.scope (m := m)
  invoke c := liftM (MonadProgram.invoke (m := m) c)

instance [EmptyCollection ω] [Append ω] [MonadProgram r m] : MonadProgram r (WriterT ω m) where
  scope := MonadProgram.scope (m := m)
  invoke c := liftM (MonadProgram.invoke (m := m) c)

/-- Reusable sequences inline their operations. An explicit call records
an invocation subject to leaf and target admission. -/
instance (priority := low) : MonadProgram r (Builder r Γ) where
  literal := id
  emit := MonadDevice.emitStatic (V := Expr Γ)
  pulse := MonadDevice.pulse (V := Expr Γ)
  compound := Builder.normalize Expr.lit
  scope := Γ
  invoke c := ⟨fun ctx => do
    let contract ← c.bindContract
    (UserOp.emit (.invoke c contract)).fromContext ctx⟩

/-- Both targets require an exact input tuple. Imports have no definition to evaluate. -/
class CallTarget (α : Type) (r : outParam Rig) (ps : outParam Parameters) where
  invoke : {Γ : Scope} → α → Tuple Ty.Value (inputTypes ps) → Invocation r Γ

instance : CallTarget (Callable r ps ts) r ps := ⟨fun {Γ} f args => .wired (Source.requestIn Γ f args)⟩
instance : CallTarget (CommandImport r) r [] := ⟨fun {_} c _ => .command c⟩
instance : CallTarget (MasterPulse r) r [] := ⟨fun {_} p _ => .imported p⟩

def call [MonadProgram r m] (f : α) [CallTarget α r ps]
    (args : Tuple Ty.Value (inputTypes ps)) : m Unit :=
  MonadProgram.invoke (CallTarget.invoke f args)

def callOn [MonadProgram r m] (board : BoardId r) (f : Callable ⟨#[]⟩ ps ts)
    (args : Tuple Ty.Value (inputTypes ps)) : m Unit :=
  MonadProgram.invoke (.compute board (Source.requestIn _ f args))

/-- A scoped request can be recorded before its delivery ABI is selected. -/
def Source.Request.invoke [MonadProgram r m]
    (q : Request r ps ts (MonadProgram.scope (m := m))) : m Unit :=
  MonadProgram.invoke (.wired q)

def Source.EventSource.await (source : EventSource r) : Build r Γ E Unit :=
  Build.add (.emit (.sync source))

def Source.Inbox.arrived (box : Inbox r) : EventSource r := .message box

def TrigIn.rising (pin : TrigIn r) : EventSource r := .edge pin true none
def TrigIn.falling (pin : TrigIn r) : EventSource r := .edge pin false none

/-- Capture the raw timestamp of the selected edge. Its width and clock
domain belong to the board. -/
def Source.EventSource.awaitStamp (source : EventSource r) (dst : Cell r) : Build r Γ E Unit :=
  match source with
  | .edge pin rising none => EventSource.await (.edge pin rising (some dst))
  | _ => Build.fail "timestamp requires a GPIO edge"

/-- Omit the offset for earliest coordinated resume. Explicit zero requests
the edge itself. A following wait always uses the new local cursor. -/
def waitTrigger (pin : TrigIn r) (startAfter : Option Duration := none) : Build r Γ E Unit :=
  EventSource.await (.trigger pin (startAfter.elim .asap TriggerStart.after))

/-- The duration column is resolved against the declared shot schema. -/
def waitTriggerFor (pin : TrigIn r) (startAfter : Expr Γ .duration) : Build r Γ E Unit :=
  match startAfter with
  | .lit d => waitTrigger pin (some d)
  | .input i => EventSource.await (.trigger pin (.parameter Γ.schema.fields[i.index].name))
  | _ => Build.fail "startAfter requires a literal or duration input"

/-- The arm and wait name the same inbox by construction. Restrict the
intervening region to immediate operations. An entry must also establish
a protocol bound on the earliest wake relative to hold. -/
def Source.Inbox.awaitAfter (box : Inbox r) (prepare : Build r Γ E Unit) :
    Build r Γ E Unit := ⟨fun ctx => do
  let (_,body) ← prepare.fromContext ctx
  unless immediate body do throw "invalid operation while armed"
  return ((), .seq (.emit (.arm box)) (.seq body (.emit (.sync box.arrived))))⟩
where
  immediate : Block r Γ E → Bool
    | .seq a b => immediate a && immediate b
    | .emit (.external ..) | .emit (.publish ..) => true
    | .wait t => t.lower == 0 && t.upper == 0
    | _ => false

namespace Source.Mailbox
variable {P : Type → Type}

def In.arrived (box : In r P) := box.slot.arrived

def In.awaitAfter (box : In r P) (prepare : Build r Γ E Unit) :=
  box.slot.awaitAfter prepare

def In.read [Codec P] (box : In r P) : Build r Γ E (P (Expr Γ .word)) := do
  let hi ← Build.capture box.slot.owner (.receive box.slot 0 ·)
  let lo ← Build.capture box.slot.owner (.receive box.slot 1 ·)
  return Codec.unpack (hi,lo)

def Out.send [Codec P] (box : Out r P) (value : P (Expr Γ .word)) : Build r Γ E Unit :=
  let (hi,lo) := Codec.pack value
  Build.add (.emit (.publish box.sender box.target.slot hi lo))

end Source.Mailbox
end CatSeq
