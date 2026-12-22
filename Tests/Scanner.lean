import RTMQ.Checker.Scan.Launch
import Tests.Reentry
import Tests.HostMaster
import Pipeline.RTMQ.Onboard.Master

namespace Tests.Scanner
open CatSeq CatSeq.Source CatSeq.Template CatSeq.Observation
open Pipeline.RTMQ.Onboard RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Controller.Onboard
open Tests.HostMaster
open Tests.Reentry (abi physical)

def program : Builder rack {schema := widths} Unit := do
  Build.add (.pulse gate width)
  Build.add (.wait (.fixed 1·us))

def start := compileTemplate 37 fabric physical program
def driver := (start.toOption.get (by decide +kernel)).2
def plan := ((driver.image 0).toOption.get (by decide +kernel)).plan
def table : Source.Buffer rack .input 20 := ⟨0,1⟩
def compiled := LocalScan.compile driver table 100
def job := compiled.toOption.get (by decide +kernel)
def inv : IdleInvariant rack := {board := fun _ => {pins := ⟨1,0⟩}}
def tr := (CheckedTransition.register inv "slot" (.single 0) (Tests.Reentry.input 0)
  (wait 320·ns)).toOption.get (by decide +kernel)
def ctrl := (Primary.prepare (r := rack) (.single 0) inv physical abi
  (fun _ _ => ⟨1,11,12⟩) 30).toOption.get (by decide +kernel)
def buildScan := Experiment.compileScan abi 30 job tr tr 9 false
def payload := buildScan.toOption.get (by decide +kernel)
def link := payload.link ctrl
def output := link.toOption.get (by decide +kernel)
def im := output.image.words

theorem layout : Scan.layout im ∧ Scan.Located im 200 (Scan.init 4) := by decide +kernel

def prefixRun := (Tests.Reentry.launch im 1 1).bind (runImage im 114)
def entry := prefixRun.get (by decide +kernel)

private theorem unpack {α} {a : Except String α} {x} (h : a.toOption = some x) : a = .ok x := by
  cases a <;> first | contradiction | simp_all [Except.toOption]

def rows (b : Nat → Binding widths) (run : Word) : Scan.Rows :=
  fun i => ⟨w (b i),run,BitVec.ofNat 32 (i+1)⟩

def readback (ram : Vector Word 16384) (b : Nat → Binding widths) (run : Word) (n : Nat) :=
  run ≠ 0 ∧ ∀ j, j < n →
    let p := 200+4*j
    [ram.getD p 0,ram.getD (p+1) 0,ram.getD (p+2) 0,ram.getD (p+3) 0] =
      plan.values (b j) ++ [run,BitVec.ofNat 32 (j+1)]

theorem installed {n : Nat} {buf : Source.Buffer rack .input n} {scan : LocalScan driver}
    {pr : Experiment.ScanProgram (r := rack) (i := 0) inv scan} {image : Experiment.ScanImage scan}
    (compile : LocalScan.compile driver buf 100 = .ok scan)
    (package : Experiment.compileScan abi 30 scan tr tr 9 false = .ok pr)
    (link : pr.link ctrl = .ok image) :
    scan.first = 200 ∧ scan.stride = 4 ∧ scan.count = n/4 ∧ 0 < scan.count ∧
    pr.package.boards.toList.map Prod.fst = [0] ∧ pr.package.accepts ctrl.abi ctrl.host ∧
    image.image.words.size ≤ RTMQ.Storage.driverTextLimit := by
  obtain ⟨_,base,cnt,pos,board,look,stride⟩ := LocalScan.dimensions compile
  obtain ⟨same,_,⟨_,_,_,_,members⟩,_⟩ := Experiment.scan_compiled package
  rw [← same] at look
  have inst : driver.image 0 = .ok _ := unpack
    (Option.some_get (show (driver.image 0).toOption.isSome by decide +kernel)).symm
  rw [inst] at look
  cases look
  have four : scan.stride = 4 := stride.trans (by decide +kernel)
  rw [four] at cnt
  obtain ⟨j,actual⟩ := Experiment.linked_scan link
  obtain ⟨accepts,_,placements⟩ := Primary.Resident.resolved actual
  have present : ctrl.boards[0]?.isSome := by decide +kernel
  obtain ⟨⟨i,obj⟩,at0⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨x,_,_,atImage,_,_,size,_⟩ := placements 0 i obj at0
  change some (j,image.image) = some (i,x) at atImage
  cases atImage
  exact ⟨base,four,cnt,pos,members,accepts,size⟩

theorem words (b : Binding widths) :
    plan.values b = [BitVec.ofNat 32 (w b), BitVec.ofNat 32 (w b-1)] := by
  have lo := (range b).1
  have a' : plan.timers.toList.map (·.delay) = [width - Time.fixed ⟨1⟩] := by decide +kernel
  have b' : plan.payload b = [BitVec.ofInt 32 b.values[0].scalar] := by rfl'
  have a : plan.values b =
      [BitVec.ofInt 32 (width.eval b).cycles, BitVec.ofInt 32 ((width.eval b).cycles-1)] := by
    have m := congrArg (List.map (fun t => BitVec.ofInt 32 (Time.eval t b).cycles)) a'
    have v : (width.eval b).cycles = b.values[0].scalar := by
      simp [width,Time.eval,Time.input]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,Time.eval_sub,Time.eval_fixed] at m
    rw [Plan.values,b']
    change _ ++ List.map (fun x => BitVec.ofInt 32 (x.delay.eval b).cycles) plan.timers.toList = _
    rw [m,← v]
    rfl
  rw [a]
  unfold w
  congr 2
  · rw [← BitVec.ofInt_natCast,Int.toNat_of_nonneg (by omega)]
  · rw [← BitVec.ofInt_natCast]
    congr 1;omega

def source : UserBlock rack {schema := widths} := .seq (.pulse gate width) (.wait (.fixed 1·us))
theorem events (b : Binding widths) :
    program.run = .ok ((),source) ∧
    execute b {} 0 [] 0 0 source =
      some ⟨⟨w b+250⟩,[⟨0,gate,true⟩,⟨⟨w b⟩,gate,false⟩]⟩ := by
  have lo := (range b).1
  refine ⟨rfl,?_⟩
  simp only [source,execute,Time.eval_fixed]
  have ht : 0 < (width.eval b).cycles := by omega
  have eq : 0 + width.eval b = ⟨w b⟩ := by
    change Duration.mk (0+_) = _
    unfold w
    rw [Int.zero_add,Int.toNat_of_nonneg (by omega)]
  simp only [guard,ht,↓reduceIte,eq,Region.append,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem readback_slots {s : Master.State} {run : Word} {b : Nat → Binding widths} {k : Nat}
    (fit : 200+4*(k+1) ≤ 16384) (h : readback s.ext.scratch b run (k+1)) :
    Scan.loaded s (rows b run) k := by
  intro j le
  obtain ⟨lo,hi⟩ := range (b j)
  have atRow := h.2 j (by omega)
  simp only [words,List.cons_append,List.nil_append,List.cons.injEq] at atRow
  refine ⟨?_,?_,by omega,atRow.2.1,atRow.2.2.1,atRow.2.2.2.1⟩ <;> simp only [rows,w] <;> omega

theorem accepted {n : Nat} {buf : Source.Buffer rack .input n} {scan : LocalScan driver}
    {pr : Experiment.ScanProgram (r := rack) (i := 0) inv scan} {image : Experiment.ScanImage scan}
    (compile : LocalScan.compile driver buf 100 = .ok scan)
    (package : Experiment.compileScan abi 30 scan tr tr 9 false = .ok pr)
    (link : pr.link ctrl = .ok image)
    (code : Scan.Located image.image.words 200 (Scan.init (scan.count-1)))
    (body : Scan.layout image.image.words) (fit : 200+4*scan.count ≤ 16384)
    {s : Master.State} (start : Scan.Valid s)
    {b : Nat → Binding widths} {run : Word}
    (ram : readback s.ext.scratch b run scan.count) :
    pr.package.accepts ctrl.abi ctrl.host ∧ image.image.words.size ≤ RTMQ.Storage.driverTextLimit ∧
    Scan.certified image.image.words s (rows b run) (Scan.rowsRun s.ext.scratch[15] scan.count) := by
  obtain ⟨_,_,_,pos,_,resolved,size⟩ := installed compile package link
  have eq : scan.count-1+1 = scan.count := by omega
  have slots := readback_slots (s := s) (k := scan.count-1) (by omega) (by rw [eq];exact ram)
    (run := run) (b := b)
  have exec := Scan.launched start _ (by omega) code body _ slots
  rw [eq] at exec
  exact ⟨resolved,size,exec⟩

def rowWord (b : Nat → Binding widths) (run : Word) (j m : Nat) : Word :=
  match m with
  | 0 => BitVec.ofNat 32 (w (b j))
  | 1 => BitVec.ofNat 32 (w (b j)-1)
  | 2 => run
  | _ => BitVec.ofNat 32 (j+1)

def ram (b : Nat → Binding widths) (run stop : Word) : Vector Word 16384 :=
  Vector.ofFn fun i =>
    let j := (i.val-200)/4
    if i.val < 200 then if i.val = 15 then stop else entry.ext.scratch[i]
    else rowWord b run j ((i.val-200)%4)

theorem cell {n : Nat} (f : Fin n → Word) (i : Nat) (h : i < n) :
    (Vector.ofFn f).getD i 0 = f ⟨i,h⟩ := by simp [Vector.getD,h]

theorem idx (b : Nat → Binding widths) (run stop : Word) (j : Nat) (fit : 200+4*j+3 < 16384) (m : Nat) (lt : m < 4) :
      (ram b run stop).getD (200+4*j+m) 0 =
      rowWord b run j m := by
    have fit' : 200+4*j+m < 16384 := by omega
    unfold ram
    rw [cell _ _ fit']
    dsimp only
    rw [ite_eq_right (show ¬200+4*j+m < 200 by omega),
      show (200+4*j+m-200)/4 = j by omega,show (200+4*j+m-200)%4 = m by omega]

theorem present (b : Nat → Binding widths) (run stop : Word) (nz : run ≠ 0)
    (n : Nat) (fit : 200+4*n ≤ 16384) : readback (ram b run stop) b run n := by
  refine ⟨nz,?_⟩
  intro j h
  have idx := idx b run stop j (by omega)
  dsimp only
  rw [words]
  simp only [List.cons_append,List.nil_append,List.cons.injEq]
  exact ⟨idx 0 (by decide),idx 1 (by decide),idx 2 (by decide),idx 3 (by decide),trivial⟩

def readyCheck (s : Master.State) :=
  s.pc == 200 && s.wallClock == 395 && s.stk == 192 && s.rsm == 4 && s.holdAt.isNone &&
  !s.pendingResume && !s.resumeMisaligned && s.ext.deadline.isNone && s.chiStaged.isNone &&
  s.fetchAt == 395 && s.stkReadReadyAt ≤ 395 && s.stkWriteReadyAt ≤ 395 &&
  s.ext.board.ttl &&& 1 == 0 && s.ext.board.dio.getD 0 0 == 0 && s.ext.board.trace.isEmpty &&
  (List.range 448).all (fun i => s.tcsReady.getD i 0 ≤ 395)

theorem actual : readyCheck entry := by decide +kernel

private theorem validate (s : Master.State) (ok : readyCheck s) : Scan.Valid s ∧ s.wallClock = 395 := by
  simp only [readyCheck,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
    Bool.not_eq_true',List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pc,t⟩,stk⟩,en⟩,free⟩,clear⟩,align⟩,dl⟩,hi⟩,f⟩,rd⟩,wr⟩,low⟩,dir⟩,tr⟩,raw⟩ := ok
  refine ⟨?_,t⟩
  refine ⟨⟨⟨⟨⟨free,align,t.trans f.symm,by rw [pc];decide⟩,dl⟩,en,clear,hi⟩,
    stk,by omega,by omega,?_⟩,pc,low,by rw [dir];rfl,by simp [tr]⟩
  intro i hi
  rw [t]
  exact raw i hi

theorem valid (s : Master.State) (ok : readyCheck s) : Scan.Valid s := (validate s ok).1

/-- Concrete linked layout. The loader/readback premise concerns only
input RAM at loop entry. No host writes or requests inside the proof. -/
def observed (b : Nat → Binding widths) (run stop : Word) :=
  {entry with ext.scratch := ram b run stop}

theorem executeFive {s : Master.State} {b : Nat → Binding widths} {run : Word}
    (x : Scan.Valid s) (read : readback s.ext.scratch b run 5) :
    Scan.certified im s (rows b run) (Scan.rowsRun s.ext.scratch[15] 5) := by
  have p : compiled = .ok job := unpack (Option.some_get _).symm
  have q : buildScan = .ok payload := unpack (Option.some_get _).symm
  have r : link = .ok output := unpack (Option.some_get _).symm
  have count : job.count = 5 := by decide +kernel
  rw [← count] at read
  have done := (accepted p q r (by rw [count];exact layout.2) layout.1 (by rw [count];decide) x read).2.2
  rw [count] at done
  exact done

theorem observed_valid (b : Nat → Binding widths) (run stop : Word) :
    Scan.Valid (observed b run stop) := by
  have same (s : Master.State) (r : Vector Word 16384) :
      readyCheck {s with ext.scratch := r} = readyCheck s := rfl
  exact valid _ (by rw [observed,same];exact actual)

theorem linked (b : Nat → Binding widths) (run stop : Word) (nz : run ≠ 0) :
    Scan.certified im (observed b run stop) (rows b run) (Scan.rowsRun stop 5) := by
  have x := observed_valid b run stop
  have read : readback (observed b run stop).ext.scratch b run 5 :=
    present b run stop nz _ (by decide)
  have done := executeFive x read
  have flag : (observed b run stop).ext.scratch[15] = stop := by
    change (ram b run stop)[15] = stop
    simp [ram]
  rw [flag] at done
  exact done

theorem conflicts :
    ¬ (Experiment.compileScan abi 30 job tr tr 7 false).isOk ∧
    ¬ (do
      let overlap ← LocalScan.compile driver table 1
      discard (Experiment.compileScan abi 30 overlap tr tr 9 false)).isOk := by
  constructor <;> decide +kernel

/-- A source trace at the point of the first load. Consumption is
chronological. RTMQ stores both histories newest first. -/
inductive Matches (b : Nat → Binding widths) (run : Word) :
    Nat → Nat → Nat → Scan.History → Nat × Scan.History → Prop where
  | done : Matches b run j 0 t h (t,h)
  | step {j k t h final} (src : Region rack) (duration : Nat)
      (issued : program.run = .ok ((),source))
      (sem : execute (b j) {} 0 [] 0 0 source = some src)
      (pins : gate.pin = .master 0 rfl 0)
      (edges : src.commands = [⟨0,gate,true⟩,⟨⟨duration⟩,gate,false⟩])
      (elapsed : src.cursor = ⟨duration+250⟩)
      (tail : Matches b run (j+1) k
        (t+53+src.cursor.cycles.toNat+(if k = 0 then 60 else 63))
        { h with
          board.trace := ⟨t+53+duration,ttlAddr,1,h.board.ttl,none⟩ ::
            ⟨t+53,ttlAddr,1,masked h.board.ttl 1 1,none⟩ :: h.board.trace
          frm := Scan.message run (BitVec.ofNat 32 (j+1))
          sent := (t+53+src.cursor.cycles.toNat+23,Scan.message run (BitVec.ofNat 32 (j+1))) :: h.sent }
        final) : Matches b run j (k+1) t h final

def suffix (b : Nat → Binding widths) (run : Word) (j : Nat) : Scan.Rows :=
  fun i => rows b run (j+i)

theorem orderedRows (b : Nat → Binding widths) (run : Word) (j n t : Nat) (h : Scan.History)
    (low : h.board.ttl &&& 1 = 0) :
    Matches b run j n t h (Scan.expected (suffix b run j) n t h) := by
  induction n generalizing t j h with
  | zero => exact .done
  | succ k ih =>
    obtain ⟨issued,sem⟩ := events (b j)
    refine .step _ (w (b j)) issued sem rfl rfl rfl ?_
    rw [Scan.expected]
    have shift : (fun i => suffix b run j (i+1)) = suffix b run (j+1) := by
      funext i;unfold suffix;rw [show j+(i+1) = j+1+i by omega]
    rw [shift]
    have atZero : suffix b run j 0 = ⟨w (b j),run,BitVec.ofNat 32 (j+1)⟩ := rfl
    rw [atZero]
    simp only [Scan.History.event,Call.Pulse.drive,Nat.add_zero,Scan.ttl _ low]
    have time : t+53+((w (b j) : Int)+250).toNat = t+w (b j)+303 := by omega
    rw [time,show t+w (b j)+303+(if k = 0 then 60 else 63) =
      t+w (b j)+(if k = 0 then 363 else 366) by split <;> omega]
    exact ih _ _ _ low

theorem traced {image : Array Word} {s : Master.State} {b : Nat → Binding widths} {run : Word} {n : Nat}
    (low : s.ext.board.ttl &&& 1 = 0)
    (exec : Scan.certified image s (rows b run) n) :
    ∃ u, runImage image (4+66*n) s = some u ∧ u.pc = 271 ∧
      Matches b run 0 n (s.wallClock+4) (Scan.history (Scan.view s))
        (u.wallClock,Scan.history (Scan.view u)) ∧
      Scan.Preserved (Scan.view s) (Scan.view u) ∧ u.ext.board.ttl = s.ext.board.ttl ∧
      Scan.clean image s (4+66*n) := by
  obtain ⟨u,observedRun,_,pc,clock,hist,_,_,_,saved,ttl,csrs⟩ := exec
  refine ⟨u,observedRun,pc,?_,saved,ttl,csrs⟩
  rw [clock,hist]
  have tr := orderedRows b run 0 n (s.wallClock+4) (Scan.history (Scan.view s)) low
  have base : suffix b run 0 = rows b run := by funext i; unfold suffix;rw [Nat.zero_add]
  rw [base] at tr
  exact tr

theorem linked_source (b : Nat → Binding widths) (run stop : Word) (nz : run ≠ 0) :
    let s := observed b run stop
    let n := Scan.rowsRun stop 5
    ∃ u, runImage im (4+66*n) s = some u ∧ u.pc = 271 ∧
      Matches b run 0 n (s.wallClock+4) (Scan.history (Scan.view s))
        (u.wallClock,Scan.history (Scan.view u)) ∧
      Scan.Preserved (Scan.view s) (Scan.view u) ∧ u.ext.board.ttl = s.ext.board.ttl ∧
      Scan.clean im s (4+66*n) :=
  traced (s := observed b run stop) (observed_valid b run stop).low (linked b run stop nz)

/-- One constant shot, repeated by the installed loop. A raw memory
fixture checks a real preloaded launch, independently of the family proof. -/
def preload (stop : Word) := do
  let s ← Tests.Reentry.launch im 1 1
  let raw := (List.range 5).foldl (fun (ram : Vector Word 16384) j =>
    let p := 200+4*j
    (((ram.set! p 12).set! (p+1) 11).set! (p+2) 42).set! (p+3) (BitVec.ofNat 32 (j+1)))
    (s.ext.scratch.set! 15 stop)
  return {s with ext.scratch := raw}

def bootRun (stop : Word) := (preload stop).bind (runImage im 114)

def snapshot (stop : Word) := (bootRun stop).any fun s =>
  readyCheck s && s.ext.scratch[15] == stop &&
    (List.range 5).all fun j =>
      let p := 200 + 4*j
      [s.ext.scratch.getD p 0,s.ext.scratch.getD (p+1) 0,s.ext.scratch.getD (p+2) 0,s.ext.scratch.getD (p+3) 0] ==
        [12,11,42,BitVec.ofNat 32 (j+1)]

theorem deposited : snapshot 0 := by decide +kernel

/-- A stop posted before dispatch prevents entry altogether. The one-row
stop theorem applies to a stop observed later, at PC 200. -/
theorem early : ((preload 1).bind (runImage im 107)).any fun s =>
    s.pc == 33 && s.rsm == 2 && s.holdAt.isSome && s.ext.board.trace.isEmpty &&
    s.ext.scratch[15] == 1 := by decide +kernel

theorem preloaded :
    ∃ x s u, preload 0 = some x ∧ runImage im 114 x = some s ∧ Scan.Valid s ∧
      readback s.ext.scratch (fun _ => widths.lowerBinding) 42 5 ∧
      runImage im (114+4+66*5) x = some u ∧ u.pc = 271 ∧
      Matches (fun _ => widths.lowerBinding) 42 0 5 399 (Scan.history (Scan.view s))
        (u.wallClock,Scan.history (Scan.view u)) ∧ Scan.Preserved (Scan.view s) (Scan.view u) := by
  have pos := deposited
  simp only [snapshot,bootRun,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true,
    beq_iff_eq,List.all_eq_true,List.mem_range] at pos
  obtain ⟨s,⟨x,hx,hs⟩,⟨ok,stop⟩,slots⟩ := pos
  have a := valid s ok
  have read : readback s.ext.scratch (fun _ => widths.lowerBinding) 42 5 := by
    refine ⟨by decide,fun j le => ?_⟩
    have w0 : plan.values widths.lowerBinding = [12,11] := by rw [words];rfl
    rw [w0]
    exact slots j le
  have run := executeFive a read
  rw [stop] at run
  obtain ⟨u,exec,pc,trace,kept,_⟩ := traced a.low run
  have time := (validate s ok).2
  rw [time] at trace
  refine ⟨x,s,u,hx,hs,a,read,?_,pc,trace,kept⟩
  rw [Nat.add_assoc,runImage_add,hs,Option.bind_some]
  exact exec

end Tests.Scanner
