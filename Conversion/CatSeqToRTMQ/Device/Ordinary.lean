import Conversion.CatSeqToRTMQ.Device.Ttl

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec

inductive OrdinaryState (r : Rig) where
  | level (endpoint : WireEndpoint r) (high : Bool)
  | touch (endpoint : WireEndpoint r)
  | servo (c : ServoOut r) (anchor : ServoAnchor) (setup : List DspSetting)

/-- Scheduling reads the payload in physical order. Indexed interpretation
also applies the endpoint obligation immediately to its logical shadow. -/
structure Ordinary (r : Rig) (i : BoardId r) where
  access : Access r
  payload : BoardOp r.boards[i].kind
  state : OrdinaryState r

def Op.projectOrdinary {V : Ty → Type} (value : ∀ {t}, V t → Option t.Value)
    (op : Op r V) : Except String (Ordinary r op.board) :=
  match op with
  | .ttl c x => do
    let some high := value x | throw "unsupported symbolic device operation"
    return ⟨(Op.ttl c x).access, c.pin.write high, .level c.endpoint high⟩
  | .dac c x => do
    let some code := value x | throw "RSP template requires a fixed DAC or control word"
    return ⟨(Op.dac c x).access, cast (congrArg BoardOp c.kindEq.symm) (RspOp.dacInp c.channel code),
      .touch c.endpoint⟩
  | .flags i h adc x => do
    let some word := value x | throw "RSP template requires a fixed DAC or control word"
    return ⟨(Op.flags i h adc x).access, cast (congrArg BoardOp h.symm) (RspOp.control adc word),
      .touch (.output i (RspControl.pin adc))⟩
  | .servo c action setup =>
    .ok ⟨(Op.servo (V := V) c action setup).access,
      cast (congrArg BoardOp c.kindEq.symm) (RspOp.servo c.channel action setup), .servo c action setup⟩
  | .feedback .. => .error "feedback requires a checked RSP task"
  | .sample .. => .error "GPIO sample requires a realtime result"
  | .rf .. => .error "RF requires capture projection"

end CatSeq.Source
