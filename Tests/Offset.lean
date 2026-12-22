import Pipeline.RTMQ

namespace Tests.Offset
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private abbrev Program := ProgramM rack
private def pin (n : Fin 32) : TtlOut rack := .master 0 rfl n

-- Compare the source anchor and island bound to the actual fetched TTL writes.
private def replayFamily (p : CompileM rack Unit) (j : pointDomain.Index) (cursor logical tail stop : Nat)
    (edges : List (Nat × Nat × Nat)) : IO Unit := do
  let (c, .island m, env) ← IO.ofExcept (p *> CompileM.currentAnchor).runRTProgram
    | throw (IO.userError "expected a single island")
  let cfg := env 0
  let some plan := IslandScheduler.prepare .loopFixed3Word m 0 cfg.functions cfg.entryStk cfg.callerWidth
    | throw (IO.userError "offset island failed to schedule")
  let some ⟨_, run⟩ := IslandChecker.check plan j {ext := {board := {}}, rsm := 4}
    | throw (IO.userError "offset machine replay failed")
  let writes := run.exit.ext.board.trace.reverse.filterMap fun e =>
    if e.addr == ttlAddr then some (e.cycle, e.mask.toNat, e.value.toNat) else none
  let actual := (c.b, m.logicalDuration.eval 0, m.tail,
    run.exit.wallClock, writes)
  unless actual == (Int.ofNat cursor, logical, tail, stop, edges) do
    throw (IO.userError s!"unexpected offset timing {repr actual}")

private def replay (p : Program Unit) (j : pointDomain.Index) (cursor logical tail stop : Nat)
    (edges : List (Nat × Nat × Nat)) : IO Unit :=
  replayFamily (ProgramM.lower p) j cursor logical tail stop edges

private def delayed : Program Unit := do
  par
  | lag 10·us do (pin 0).high
  | wait 5·us
  (pin 1).high

rtdef mark (t : TtlOut r) := do
  t.high
  wait 1·us
  t.low

private def laterCall : Program Unit := do
  lag 2·us do call (mark (pin 0)) ()

private def scan (gap : Duration) : CompileM rack Unit := do
  CompileM.Core.wait gap
  ProgramM.lower do
    lead 80·ns do
      lag 20·ns do (pin 0).high
    lag 40·ns do (pin 1).high

private abbrev Stack := ReaderT Duration (WriterT (Array Duration) (ExceptT String Program))

private def logged : Stack Unit := do
  wait 2·us
  par
  | lag (← read) do tell #[← currentCursor]
  | lead 1·us do tell #[← currentCursor]
  tell #[← currentCursor]

private def rejectsFamily (p : CompileM r Unit) (reason : String) : IO Unit := do
  let .error e := p.runRTProgram | throw (IO.userError s!"expected rejection {reason}")
  unless e == reason do throw (IO.userError s!"expected {reason}, got {e}")

private def rejects (p : ProgramM r Unit) (reason : String) : IO Unit :=
  rejectsFamily (ProgramM.lower p) reason

private abbrev radio : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩
private def futureTone : ProgramM radio Unit := do
  let rf : RfChan radio := RfChan.onPort {board := 0} .full 0
  lag 2·us do rf.set 1·MHz 0.1·FS
  rf.update {freq := 2·MHz}

def check : IO Unit := do
  -- 4 ns/tick. The join is at 5 µs, the delayed edge at 10 µs.
  replay delayed 0 1250 1250 1251 2501 [(1250,2,2),(2500,1,3)]
  replay (delayed *> wait 6·us) 0 2750 2750 0 2750 [(1250,2,2),(2500,1,3)]
  let early : Program Unit := do
    lead 5·us do
      (pin 0).high
      wait 6·us
      (pin 1).high
    (pin 2).high
  replay early 0 0 1250 251 1501 [(0,1,1),(1250,4,5),(1500,2,7)]
  let emptyWait : Program Unit := do
    lag 0·us do wait 3·us
    lag 4·us do wait 6·us
    wait 1·us
  replay emptyWait 0 250 250 0 250 []
  let anchored : Program Unit := do
    wait 1·us
    stage "reference" do
      lag 2·us do
        at 3·us do (pin 0).high
  replay anchored 0 250 250 751 1001 [(1000,1,1)]
  -- The CALL grid includes return time beyond the last edge at cycle 750.
  replay laterCall 0 0 0 764 764 [(500,1,1),(750,1,0)]
  for j in List.finRange 3 do
    let t := 100 + 10 * j.val
    replayFamily (scan ⟨t⟩) 0 t t 11 (t+11) [(t-15,1,1),(t+10,2,3)]
  let (result, _) ← IO.ofExcept ((logged 3·us).run.run.run)
  unless result.toOption == some ((), #[5·us,1·us,2·us]) do
    throw (IO.userError "offset stack lost parallel timestamps")
  let failed : Stack Unit := do lag 1·us do throw "typed failure"
  let (failure, _) ← IO.ofExcept ((failed 3·us).run.run.run)
  unless failure matches .error "typed failure" do throw (IO.userError "lag lost typed error")
  rejects (withLag (-1·us) (pure ()) : Program Unit) "negative lag"
  rejects (withLead (-1·us) (pure ()) : Program Unit) "negative lead"
  rejectsFamily (CompileM.Core.offset 0 CompileM.flushIsland : CompileM rack Unit) "elastic control in rigid window"
  rejects (parAll [(pin 0).low, withLag 1·us (pin 0).high] : Program Unit)
    "parallel writes share an endpoint"
  rejects (withLag 1·us (pin 0).high *> (pin 0).low : Program Unit) "out-of-order endpoint access"
  rejects futureTone "out-of-order endpoint access"
  IO.println "Scoped lead/lag: replay, affine timing, parallel joins, stack and rejection checks passed"

end Tests.Offset
