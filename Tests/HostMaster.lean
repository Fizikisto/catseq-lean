import Conversion.CatSeqToRTMQ.Observation.Epoch
import RTMQ.Conversion.ScheduleToMachine.Master
import Pipeline.RTMQ.Host.Refinement
import CatSeq.DSL.Builder
namespace Tests.HostMaster
open CatSeq CatSeq.Source CatSeq.Template Pipeline.RTMQ.Host RTMQ.IR RTMQ.Spec RTMQ.Lowering
abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
def gate : TtlOut rack := .master 0 rfl 0
def marker : TtlOut rack := .master 0 rfl 1
abbrev widths := Schema.ticks 12 9988
def width : Time widths := .input ⟨0,by decide⟩ rfl
def exposureOf (lo span : Nat) : Builder rack {schema := Schema.ticks lo span} Unit := do
  Build.add (.lead (.fixed ⟨500⟩) (.emit (.edge marker true)))
  Build.add (.pulse gate (.input ⟨0,by exact Nat.zero_lt_succ 0⟩ rfl))
  Build.add (.emit (.edge marker false))
def exposure := exposureOf 12 9988
def build := compileTemplate fabric exposure widths.lowerBinding

open RTMQ.Lowering.Master
def w (b : Binding widths) := (width.eval b).cycles.toNat
theorem all_ok (a : Binding widths) : (compileTemplate fabric exposure a).isOk = true := by rfl'
theorem range (b : Binding widths) : 12 ≤ (width.eval b).cycles ∧ (width.eval b).cycles ≤ 10000 := by
  exact width.eval_bounds b
def expected (start t : Nat) : View :=
  ⟨start+503+t,4,[⟨start+502+t,ttlAddr,3,4,none⟩,⟨start+502,ttlAddr,1,7,none⟩,
     ⟨start+2,ttlAddr,2,6,none⟩]⟩

open CatSeq.Observation
def region (d : Duration) : Region rack :=
  ⟨d,[⟨⟨-500⟩,marker,true⟩,⟨0,gate,true⟩,⟨d,gate,false⟩,⟨d,marker,false⟩]⟩
def treeOf {s : Schema} (t : Time s) : UserBlock rack {schema := s} :=
  .seq (.lead (.fixed ⟨500⟩) (.emit (.edge marker true)))
    (.seq (.pulse gate t) (.emit (.edge marker false)))
def epochOf {s : Schema} (t : Time s) : UserBlock rack {schema := s} :=
  .seq (.lead (.fixed ⟨500⟩) (.emit (.edge marker true)))
    (.seq (.pulse gate t) (.seq (.emit (.edge marker false)) (.wait (.fixed 0))))

theorem source {s : Schema} (b : Binding s) (t : Time s) (h : 0 < (t.eval b).cycles) :
    execute b {} 0 [] 0 0 (epochOf t) = some (region (t.eval b)) := by
  simp only [epochOf,execute,Block.lead,Event.edge,Time.eval_fixed]
  have zero (u : Duration) : 0 + u = u ∧ u + 0 = u := by
    change Duration.mk (0 + u.cycles) = u ∧ Duration.mk (u.cycles+0) = u
    rw [Int.zero_add, Int.add_zero]
    exact ⟨rfl,rfl⟩
  simp [fun x => (zero x).1,fun x => (zero x).2,h,guard,Region.append,region]
  <;> rfl

def observed (x : View) : List ImageReplay.Event :=
  x.trace.reverse.map fun e => ⟨e.cycle,.ttl e.value⟩

theorem latch (a b c : Nat) (ab : a < b) (bc : b < c) :
    latchTrace 4 [⟨a,1,true⟩,⟨b,0,true⟩,⟨c,0,false⟩,⟨c,1,false⟩] =
      some [⟨a,.ttl 6⟩,⟨b,.ttl 7⟩,⟨c,.ttl 4⟩] := by
  let one : Latch := ⟨6,2,[⟨a,.ttl 6⟩]⟩
  let two : Latch := ⟨7,1,⟨b,.ttl 7⟩ :: one.out⟩
  let three : Latch := ⟨6,1,⟨c,.ttl 6⟩ :: two.out⟩
  have first : Latch.apply {level := 4} ⟨a,1,true⟩ = some one := by rfl'
  have second : one.apply ⟨b,0,true⟩ = some two := by
    simp +ground [one,two,Latch.apply,guard,Nat.le_of_lt ab,Nat.ne_of_lt ab]
  have third : two.apply ⟨c,0,false⟩ = some three := by
    simp +ground [two,three,Latch.apply,guard,Nat.le_of_lt bc,Nat.ne_of_lt bc]
  have last : three.apply ⟨c,1,false⟩ = some ⟨4,3,⟨c,.ttl 4⟩ :: two.out⟩ := by
    simp +ground [three,Latch.apply,guard]
  simp only [latchTrace,List.foldlM_cons,first,Option.bind_eq_bind,Option.bind_some,second,
    third,last,List.foldlM_nil,Option.pure_def]
  rfl

theorem ordered (t : Nat) :
    (region ⟨t⟩).ordered pinOffset = (region ⟨t⟩).commands := by
  simp +ground [Region.ordered,Region.ordered.insert,region,pinOffset,gate,marker,
    TtlPin.index,BoardDescriptor.issueOffset,BoardDescriptor.issueDelay]

theorem origin (base t : Nat) (lower : 0 < t) :
    clock (.shot base) ⟨t⟩ [⟨t,2,t+1⟩,⟨0,1,1⟩,⟨-500,0,-499⟩] =
      ⟨base+502,base+503+t,base+503+t⟩ := by
  simp [clock,Start.ready]
  <;> omega

theorem reference (base t : Nat) (lower : 12 ≤ t) :
    projectMaster (r := rack) 0 (.shot base) 4 (region ⟨t⟩) =
      some ⟨⟨base+502,base+503+t,base+503+t⟩,observed (expected base t)⟩ := by
  unfold projectMaster
  rw [ordered]
  simp +ground [MasterScan.add,region,gate,marker,pinOffset,BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,TtlPin.index,guard,
    Nat.ne_of_gt (show 0 < t by omega)]

  rw [origin base t (by omega)]
  have shift : ((base+502 : Nat) + (-500 : Int)).toNat = base+2 := by omega
  have sum : ((base+502 : Nat) + (t : Int)).toNat = base+502+t := by omega
  simp only [shift,sum]
  exact (congrArg (fun xs => xs.bind (fun ys => some (Exposure.mk ⟨base+502,base+503+t,base+503+t⟩ ys)))
    (latch (base+2) (base+502) (base+502+t) (by omega) (by omega)))

theorem exit_ok (t : Nat) (h : 0 < t) :
    ∃ levels, (region ⟨t⟩).exit (masterLevels 0 4) = some levels ∧
      ∀ p : Fin 32, (4 : Word).getLsbD p.val =
        levels (.master 0 rfl p) := by
  have nz : (0:Int) ≠ t := by omega
  simp +ground [Region.exit, Region.ordered, Region.ordered.insert,region,gate,marker,nz,guard]
  <;> decide +kernel

theorem exposure_reference (base : Nat) (b : Binding widths) :
    masterExposure exposure b {} 0 (.shot base) 4 =
      some ⟨⟨base+502,base+503+w b,base+503+w b⟩,observed (expected base (w b))⟩ := by
  have lo := (range b).1
  have wide : 12 ≤ w b := by unfold w; omega
  have widthEq : width.eval b = ⟨w b⟩ := by
    unfold w
    rw [Int.toNat_of_nonneg (by omega)]
  obtain ⟨exit,valid,_⟩ := exit_ok (w b) (by omega)
  have p : exposure.run = .ok ((),treeOf width) := by rfl'
  have epochs : (treeOf width).epochs = .last (epochOf width) := by rfl'
  unfold masterExposure
  rw [observe_run p,epochs,history,source b width (by omega),widthEq]
  simp only [Option.bind_eq_bind,Option.bind_some,valid,Option.pure_def,Option.map_some]
  exact reference base (w b) wide

def edits (t : Nat) : List Mono.Edit := [⟨-500,2,2⟩,⟨0,1,1⟩,⟨t,3,0⟩]

theorem groups (t : Nat) : Mono.Bursts ((region ⟨t⟩).ordered pinOffset) (edits t) := by
  rw [ordered]
  have markerOn : Mono.Burst (-500) 0 [Mono.cmd (-500) 1 true] 2 2 := .first rfl
  have gateOn : Mono.Burst 0 0 [Mono.cmd 0 0 true] 1 1 := .first rfl
  have gateOff : Mono.Burst t 0 [Mono.cmd t 0 false] 1 0 := .first rfl
  have both : Mono.Burst t 0 [Mono.cmd t 0 false,Mono.cmd t 1 false] 3 0 :=
    .more (p := 1) (v := false) gateOff rfl rfl
  exact .cons markerOn (by unfold withinNibble; decide) (by unfold withinNibble; decide) (.cons gateOn (by unfold withinNibble; decide) (by unfold withinNibble; decide)
    (.cons both (by unfold withinNibble; decide) (by unfold withinNibble; decide) .nil))

private theorem run {lo span : Nat} {a b : Binding (Schema.ticks lo span)}
    {old : Shot rack (Schema.ticks lo span)} (positive : 0 < lo)
    (compiled : compileTemplate fabric (exposureOf lo span) a = .ok ((),old))
    (s : State) (launch : Launch s) (latched : s.ext.board.ttl = 4) :
    let dt : Time (Schema.ticks lo span) := .input ⟨0,by exact Nat.zero_lt_succ 0⟩ rfl
    ∃ u, Complete (old.bind b).materialize.boards[0].2.data s u
      (expected s.wallClock (dt.eval b).cycles.toNat) := by
  let dt : Time (Schema.ticks lo span) := .input ⟨0,by exact Nat.zero_lt_succ 0⟩ rfl
  let t := (dt.eval b).cycles.toNat
  have bounds := (dt.eval_bounds b).1
  change dt.lower.cycles ≤ (dt.eval b).cycles at bounds
  have low : dt.lower.cycles = lo := by
    simp only [dt,Time.lower,Time.input,Affine.eval_input]
    rfl
  rw [low] at bounds
  have pos : 0 < t := by unfold t; omega
  have active := source b dt (by omega)
  have et : dt.eval b = ⟨t⟩ := by unfold t; rw [Int.toNat_of_nonneg (by omega)]
  rw [et] at active
  have built : (exposureOf lo span).run = .ok ((),treeOf dt) := by rfl'
  have epoch : (treeOf dt).epochs = .last (epochOf dt) := by rfl'
  have shape : Mono.Straight _ (epochOf dt) :=
    .seq (.offset .edge) (.seq .pulse (.seq .edge .wait))
  obtain ⟨_,valid,_⟩ := exit_ok t pos
  have exit : ((region ⟨t⟩).exit (masterLevels 0 s.ext.board.ttl)).isSome := by
    rw [latched,valid]; rfl
  have order : Mono.Chronological (edits t) := by simp [Mono.Chronological,edits]; omega
  obtain ⟨u,y,done,eq,_⟩ :=
    realize built epoch shape active exit (groups t) order compiled launch
  refine ⟨u,?_⟩
  have timing : clock (.shot s.wallClock) (region ⟨t⟩).cursor (Mono.demand (edits t) 0).reverse =
      ⟨s.wallClock+502,s.wallClock+503+t,s.wallClock+503+t⟩ := origin _ _ pos
  rw [eq,timing] at done
  have shift : ((s.wallClock+502 : Nat) + (-500 : Int)).toNat = s.wallClock+2 := by omega
  have last : ((s.wallClock+502 : Nat) + (t : Int)).toNat = s.wallClock+502+t := by omega
  simp only [edits,draw,View.edit,View.delay,view,launch.empty,latched,shift,last,
    Int.add_zero,Int.toNat_natCast] at done
  exact done

/-- Relative to the first write, the other edges occur exactly 500 and
500 + T ticks later. The full observed trace comes from the terminal state. -/
theorem exposure_refines {old : Shot rack widths} (a b : Binding widths)
    (compiled : compileTemplate fabric exposure a = .ok ((),old))
    (s : State) (launch : Launch s) (latched : s.ext.board.ttl = 4) :
    ∃ u, Complete (old.bind b).materialize.boards[0].2.data s u (expected s.wallClock (w b)) ∧
      masterExposure exposure b {} 0 (.shot s.wallClock) 4 =
        some ⟨⟨s.wallClock+502,s.wallClock+503+w b,s.wallClock+503+w b⟩,observed (view u)⟩ ∧
      u.holdAt = some (s.wallClock+506+w b) := by
  obtain ⟨u,h⟩ := run (b := b) (by decide) compiled s launch latched
  refine ⟨u,h,?_,?_⟩
  · rw [h.visible]
    exact exposure_reference _ _
  · have clk := congrArg View.clock h.visible
    change u.wallClock = s.wallClock+503+w b+2 at clk
    rw [h.stopped.held, clk]
    congr 1
    omega

private def layoutCheck (lo span : Nat) :=
  (compileTemplate fabric (exposureOf lo span) (Schema.ticks lo span).lowerBinding).map
    fun x => x.2.boards[0].1.body.length

example : layoutCheck 11 9989 = .error "variable gap lacks a fixed three-word TIM layout" := by
  rfl'

theorem short_layout : layoutCheck 11 0 = .ok 14 := by rfl'

/-- T = 11 leaves ten ticks of fixed linear delay. Derive the complete
fetched run from the same theorem used for the variable timer below. -/
theorem short_fixed (s : State) (launch : Launch s) (latched : s.ext.board.ttl = 4) :
    let b := (Schema.ticks 11 0).lowerBinding
    ∃ old u, compileTemplate fabric (exposureOf 11 0) b = .ok ((),old) ∧
      Complete (old.bind b).materialize.boards[0].2.data s u (expected s.wallClock 11) := by
  have ok := short_layout
  unfold layoutCheck at ok
  cases h : compileTemplate fabric (exposureOf 11 0) (Schema.ticks 11 0).lowerBinding with
  | error => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨⟨⟩,old⟩ := pair
    obtain ⟨u,done⟩ := run (b := (Schema.ticks 11 0).lowerBinding) (by decide) h s launch latched
    exact ⟨old,u,h,done⟩

theorem mismatches (base : Nat) (b : Binding widths) :
    let t := base+502+w b
    let head := [ImageReplay.Event.mk (base+2) (.ttl 6),⟨base+502,.ttl 7⟩]
    let got := observed (expected base (w b))
    got ≠ head ++ [⟨t+1,.ttl 4⟩] ∧
    got ≠ head ++ [⟨t,.ttl 4⟩,⟨t+1,.ttl 4⟩] ∧
    got ≠ head ++ [⟨t,.ttl 5⟩] := by
  simp +ground [observed,expected]

end Tests.HostMaster
