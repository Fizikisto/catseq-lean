import RTMQ.Checker.Scan.Iteration
namespace RTMQ.Lowering.Scan
open RTMQ.Spec
variable {d : Data} {p t : Nat} {w n job epoch : Word}

def message (run epoch : Word) : Frame := #v[epoch,run,9,30]

def write (frm : Frame) (i : Fin 4) (w : Word) :=
  let m : Word := if i.val == 3 then 0x01F0FFFF else if i.val == 2 then 0x007FFFFF else -1
  frm.set! i.val (w &&& m)
theorem updated (d : Data) (t : Nat) (i : Fin 4) (w : Word) :
    (d.stage t i w).frm = write d.frm i w := rfl
theorem wr (f : Frame) (i : Fin 4) (w : Word) (j : Nat) (h : j < 4) :
    (write f i w)[j] = if i.val = j then
      w &&& (if i.val == 3 then 0x01F0FFFF else if i.val == 2 then 0x007FFFFF else -1)
    else f[j] := by
  simp [write,Vector.set!,Array.setIfInBounds,Array.getElem_set,i.isLt]

theorem logged_data (d : Data) (t : Nat) (job epoch : Word) :
    (logged d t job epoch).scratch = d.scratch := rfl

theorem transmitted (d : Data) (t : Nat) (job epoch : Word) :
    (logged d t job epoch).frm = message job epoch ∧
    (logged d t job epoch).sent = (t+7,message job epoch) :: d.sent := by
  have full (x : Word) : x &&& 4294967295#32 = x := BitVec.and_allOnes
  have msg : (logged d t job epoch).frm = message job epoch := by
    unfold logged
    rw [updated,updated,updated,updated]
    apply Vector.ext
    intro i hi
    have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases k with h|h|h|h <;> subst i <;> rw [wr,wr,wr,wr]
    · exact full epoch
    · exact full job
    · rfl
    · rfl
  exact ⟨msg,by rw [← msg];rfl⟩

theorem progressFrame (d : Data) (p t : Nat) (w n job epoch : Word) :
    let x := result d p t w n job epoch
    x.get 36 = BitVec.ofNat 32 (p+4) ∧ x.get 37 = left (n-1) d.scratch[15] ∧
      x.scratch = d.scratch := by
  dsimp only
  simp +ground only [result,post,polled,get_put,recorded,log_get,progress,load_data,
    logged_data,active_data,addr,↓reduceIte,and_true]

  exact (summary d p t w).2.2.2

structure History where
  board : MasterState
  sent : List (Nat × Frame)
  frm : Frame

def history (d : Data) : History := ⟨d.board,d.sent,d.frm⟩

def History.event (h : History) (t width : Nat) (job epoch : Word) : History :=
  ⟨Call.Pulse.drive 1 (t+53) (Call.Pulse.drive 1 (t+53) h.board (0,1)) (width,0),
    (t+width+326,message job epoch) :: h.sent,message job epoch⟩

theorem hist_put (d : Data) (r : Reg) (v : Word) : history (d.put r v) = history d := rfl
theorem board_put (d : Data) (r : Reg) (v : Word) : (d.put r v).board = d.board := rfl
theorem sent_put (d : Data) (r : Reg) (v : Word) : (d.put r v).sent = d.sent := rfl
theorem board_log (d : Data) (t : Nat) : (logged d t job epoch).board = d.board := rfl
theorem activeBoard (d : Data) (p t : Nat) (w : Word) :
    history (active d p t w) =
      {history d with board := Call.Pulse.drive 1 (t+53) (Call.Pulse.drive 1 (t+53) d.board (0,1)) (w.toNat+1,0)} := by
  have h (x : Data) : history (pulse x (t+53) (w.toNat+1)) =
      {history x with board := Call.Pulse.drive 1 (t+53) (Call.Pulse.drive 1 (t+53) x.board (0,1)) (w.toNat+1,0)} := rfl
  rw [active,h]
  simp only [row,load,hist_put,board_put]

theorem output (d : Data) (p t : Nat) (w n job epoch : Word) :
    history (result d p t w n job epoch) =
      (history d).event t (w.toNat+1) job epoch := by
  have last (x : Data) (n stop : Word) : history (polled x n stop) = history x := by
    simp only [polled,hist_put]
  have packet (x : Data) (a : Nat) : history (recorded x a n job epoch) =
      ⟨x.board,(a+6+7,message job epoch) :: x.sent, message job epoch⟩ := by
    unfold history recorded
    rw [(transmitted ..).1,(transmitted ..).2]
    simp only [board_log,progress,board_put,sent_put]
  rw [result,post,last,packet]
  have board := congrArg History.board (activeBoard d p t w)
  have sent := congrArg History.sent (activeBoard d p t w)
  simp only [history] at board sent
  rw [board,sent,show t+(52+(2+w.toNat+1+249))+10+6+7 = t+(w.toNat+1)+326 by omega]
  rfl

end RTMQ.Lowering.Scan
