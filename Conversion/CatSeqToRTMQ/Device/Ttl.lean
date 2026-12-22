import RTMQ.Dialect.Board.Operation
import RTMQ.Analysis.Projection
import CatSeq.Dialect.Device.Operation

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- A software TTL level also drives the RSP EXT_DIO direction bit. -/
structure TtlFields where
  level : Word
  direction : Word

def TtlFields.mask (f : TtlFields) := f.level ||| f.direction

def TtlPin.fields (pin : TtlPin r) : TtlFields :=
  match pin with
  | .rsp _ _ p =>
    let level : Word := 0x10 <<< (8 * p.val)
    ⟨level, level <<< 1⟩
  | .master .. | .rwg .. => ⟨1 <<< pin.index, 0⟩

/-- One constant conversion for points, symbolic packets and CALLs. -/
def TtlPin.write (pin : TtlPin r) (high : Bool) : BoardOp r.boards[pin.board].kind :=
  let f := pin.fields
  let value := if high then f.mask else f.direction
  match pin with
  | .master _ h _ => h.symm ▸ MasterOp.ttlWrite f.mask value
  | .rwg _ _ h _ => h.symm ▸ RwgOp.ttlWrite (f.mask.truncate 4) (value.truncate 4)
  | .rsp _ h _ => h.symm ▸ RspOp.extDio f.mask value

/-- Even a negative pre-roll is an exact signed coordinate. Indexed output
has shifted by the lead already. CALL incorporates it in the raw delay. -/
theorem Source.Op.ttl_issue {V : Source.Ty → Type} (c : TtlOut r) (v : V .bit)
    (tick : Int) (valid : 0 ≤ c.lead.cycles) :
    let op := Source.Op.ttl (V := V) c v
    let b := r.boards[op.board]
    let issue := b.issueOffset tick op.access.channel op.access.gpioRead op.access.pathDelay.cycles.toNat
    issue = r.boards[c.pin.board].issueOffset (tick - c.lead.cycles) c.pin.index ∧
    issue + c.lead.cycles + b.trigSkew + b.outputDelay op.access.channel = tick := by
  have eq := r.boards[c.pin.board].path_shift tick c.pin.index c.lead.cycles.toNat false
  have cal := r.boards[c.pin.board].calibrated tick c.pin.index c.lead.cycles.toNat false
  rw [Int.toNat_of_nonneg valid] at eq cal
  exact ⟨eq.symm, cal⟩

end CatSeq
