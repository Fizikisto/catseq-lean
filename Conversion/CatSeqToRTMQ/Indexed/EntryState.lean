import RTMQ.Dialect.Program.Control
import RTMQ.Checker.BoardState
import Conversion.CatSeqToRTMQ.Device.Shadow

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- Only derive PDM source and servo state. Unknown generator coefficients
    must retain the conservative first-stage derivative clears. -/
structure EntryState (r : Rig) where
  initial : RigShadow r
  protectedPorts : EndpointMap r Unit
  floors : EndpointMap r Nat

def EntryState.sourceAt (inv : IdleInvariant r) (i : BoardId r) (port : Fin 4) : WireState r :=
  {pdmSource := some (((inv.board i).pdm >>> (4*port.val)).truncate 3)}

def EntryState.pdmRows (fab : SyncFabric r) (inv : IdleInvariant r) :=
  fab.members.flatMap fun i =>
    if r.boards[i].kind matches .rwg _ then
      (List.finRange 4).map fun port => (WireEndpoint.rwgPdm i port, sourceAt inv i port)
    else []

def EntryState.pdmShadow (fab : SyncFabric r) (inv : IdleInvariant r) : RigShadow r :=
  EndpointMap.ofList (pdmRows fab inv)

theorem EntryState.pdm_member {fab : SyncFabric r} {inv : IdleInvariant r} {i : BoardId r}
    (active : fab.participates i) (kind : r.boards[i].kind = .rwg caps) (port : Fin 4) :
    (.rwgPdm i port, sourceAt inv i port) ∈ pdmRows fab inv := by
  apply List.mem_flatMap.mpr
  exact ⟨i,(fab.mem_members i).mpr active,by simp; simp only [show r.boards[i.val].kind = .rwg caps from kind]⟩

theorem EntryState.pdm_read {fab : SyncFabric r} (inv : IdleInvariant r) {i : BoardId r}
    (active : fab.participates i) (kind : r.boards[i].kind = .rwg caps) (port : Fin 4) :
    (pdmShadow fab inv).lookup (.rwgPdm i port) = some (sourceAt inv i port) := by
  have existsRow := pdm_member (inv := inv) active kind port
  unfold pdmShadow
  generalize he : pdmRows fab inv = rows at *
  suffices ∀ xs, xs ⊆ rows → (.rwgPdm i port,sourceAt inv i port) ∈ xs →
      (EndpointMap.ofList xs).lookup (.rwgPdm i port) = some (sourceAt inv i port) from
    this rows (by exact List.Subset.refl _) existsRow
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro sub mem
    have hp := sub (List.mem_cons_self (a := a) (l := xs))
    rw [← he] at hp
    obtain ⟨j,_,row⟩ := List.mem_flatMap.mp hp
    split at row <;> try contradiction
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp row
    change ((EndpointMap.ofList xs).insert (.rwgPdm j q) _).lookup _ = _
    by_cases same : (WireEndpoint.rwgPdm j q).key = (WireEndpoint.rwgPdm i port).key
    · cases WireEndpoint.key_injective same
      exact EndpointMap.lookup_insert ..
    rw [EndpointMap.lookup_insert_ne _ (.rwgPdm j q) (.rwgPdm i port) _ same]
    apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with h|h
    · cases h; exact (same rfl).elim
    · exact h

private theorem pass {a : Prop} [Decidable a] {x y : Except String Unit}
    (h : (if a then x else y).isOk) (no : y.isOk = false) : a ∧ x.isOk := by
  split at h
  · exact ⟨by assumption,h⟩
  · simp [no] at h

private theorem skip {a : Prop} [Decidable a] {x y : Except String Unit}
    (h : (if a then x else y).isOk) (no : x.isOk = false) : y.isOk := by
  split at h
  · simp [no] at h
  · exact h

theorem EntryState.audit_mask (inv : IdleBoard) (s : NodeState (RwgExt caps))
    (ok : (inv.audit (.rwg caps) s).isOk) :
    s.ext.board.pdm = inv.pdm ∧ inv.protection.holds s.ext.board := by
  simp only [IdleBoard.audit,bind,Except.bind,pure,Except.pure] at ok
  have hp := skip ok rfl
  obtain ⟨protect,rest⟩ := pass hp rfl
  have mask := (pass (pass rest rfl).2 rfl).1
  exact ⟨eq_of_beq mask,protect⟩

theorem EntryState.audited {fab : SyncFabric r} (inv : IdleInvariant r) {i : BoardId r}
    (active : fab.participates i) (kind : r.boards[i].kind = .rwg caps)
    (s : NodeState (RwgExt caps)) (ok : ((inv.board i).audit (.rwg caps) s).isOk)
    (port : Fin 4) :
    ((pdmShadow fab inv).lookup (.rwgPdm i port)).bind WireState.pdmSource =
      some ((s.ext.board.pdm >>> (4*port.val)).truncate 3) := by
  rw [pdm_read inv active kind, (audit_mask _ _ ok).1]
  rfl

/-- RSP facts are snapshot-dependent. They cannot alias an RWG port. -/
private def withServo (entry : (i : BoardId r) → NodeState (CohExt r.boards[i].kind.State))
    (shadow : RigShadow r) (i : BoardId r) :=
  if h : r.boards[i].kind = .rsp then
    let st : NodeState (CohExt BoardKind.rsp.State) := h ▸ entry i
    (List.finRange 2).foldl (fun acc ch =>
      let lane := st.ext.board.lanes[ch]
      acc.insert (.servo i ch) {servo := some {lane}}) shadow
  else shadow

private theorem servo_frame (entry : (i : BoardId r) → NodeState (CohExt r.boards[i].kind.State))
    (j : BoardId r) (port : Fin 4) (boards : List (BoardId r)) (m : RigShadow r) :
    (boards.foldl (withServo entry) m).lookup (.rwgPdm j port) = m.lookup (.rwgPdm j port) := by
  induction boards generalizing m with
  | nil => rfl
  | cons i tail ih =>
    rw [List.foldl_cons,ih]
    unfold withServo
    split
    · generalize List.finRange 2 = channels
      induction channels generalizing m with
      | nil => rfl
      | cons ch cs step =>
        rw [List.foldl_cons,step]
        apply EndpointMap.lookup_insert_ne
        intro eq
        cases WireEndpoint.key_injective (x := .servo i ch) (y := .rwgPdm j port) eq
    · rfl

namespace EntryState

def lanePort (i : Fin 128) : Fin 4 := ⟨i.val / 32,by omega⟩

private def portRows (fab : SyncFabric r) (inv : IdleInvariant r) :=
  fab.members.flatMap fun i =>
    if r.boards[i].kind matches .rwg _ then
      let p := (inv.board i).protection
      (p.openPorts ++ p.floors.map (lanePort ·.1)).map fun j => (WireEndpoint.rwgPdm i j,())
    else []

private def floorRows (fab : SyncFabric r) (inv : IdleInvariant r) :=
  fab.members.flatMap fun i =>
    if r.boards[i].kind matches .rwg _ then
      (inv.board i).protection.floors.map fun (j,v) => (WireEndpoint.generator i j,v)
    else []

private theorem origin (xs : List (WireEndpoint r × α)) {e v}
    (ok : (EndpointMap.ofList xs).lookup e = some v) : ∃ j, (j,v) ∈ xs ∧ j.physicalKey = e.physicalKey := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases x with ⟨j,w⟩
    change ((EndpointMap.ofList xs).insert j w).lookup e = _ at ok
    by_cases h : j.physicalKey = e.physicalKey
    · have eq : ((EndpointMap.ofList xs).insert j w).lookup e = some w := by
        unfold EndpointMap.lookup EndpointMap.insert
        rw [← h,EndpointIndex.find_put];rfl
      rw [eq] at ok
      cases ok;exact ⟨j,List.mem_cons_self,h⟩
    rw [EndpointMap.lookup_insert_ne _ j e _ h] at ok
    obtain ⟨k,mem,eq⟩ := ih ok
    exact ⟨k,List.mem_cons_of_mem _ mem,eq⟩

structure Inherited (st : EntryState r) (inv : IdleInvariant r) : Prop where
  port : ∀ i j, st.protectedPorts.contains (.rwgPdm i j) →
    j ∈ (inv.board i).protection.openPorts ∨
    ∃ row ∈ (inv.board i).protection.floors, lanePort row.1 = j
  floor : ∀ i j v, st.floors.lookup (.generator i j) = some v →
    (j,v) ∈ (inv.board i).protection.floors

end EntryState

def EntryState.derive (fab : SyncFabric r) (inv : IdleInvariant r)
    (entry : (i : BoardId r) → NodeState (CohExt r.boards[i].kind.State))
    (_checked : ∀ i, fab.participates i → (inv.auditAt i (entry i)).isOk = true) :
    Except String (EntryState r) := do
  let protectedPorts := EndpointMap.ofList (EntryState.portRows fab inv)
  let floors := (EntryState.floorRows fab inv).reverse
  let entryShadow := fab.members.foldl (withServo entry) (pdmShadow fab inv)
  return ⟨entryShadow,protectedPorts,EndpointMap.ofList floors⟩

theorem EntryState.derived {fab : SyncFabric r} {inv : IdleInvariant r}
    {entry : (i : BoardId r) → NodeState (CohExt r.boards[i].kind.State)}
    {checked} {st : EntryState r} (ok : derive fab inv entry checked = .ok st)
    {i : BoardId r} (active : fab.participates i) (kind : r.boards[i].kind = .rwg caps)
    (port : Fin 4) : st.initial.lookup (.rwgPdm i port) = some (sourceAt inv i port) := by
  cases ok
  exact (servo_frame ..).trans (pdm_read inv active kind port)

namespace EntryState
theorem inherited {fab : SyncFabric r} {inv : IdleInvariant r}
    {entry : (i : BoardId r) → NodeState (CohExt r.boards[i].kind.State)}
    {checked} {st : EntryState r} (ok : derive fab inv entry checked = .ok st) :
    Inherited st inv := by
  cases ok
  constructor
  · intro i j h
    have lookup : (EndpointMap.ofList (portRows fab inv)).lookup (.rwgPdm i j) = some () := by
      change (EndpointMap.ofList (portRows fab inv)).contains (.rwgPdm i j) at h
      unfold EndpointMap.contains at h
      unfold EndpointMap.lookup
      revert h
      cases (EndpointMap.ofList (portRows fab inv)).entries.find _ <;> simp
    obtain ⟨e,member,key⟩ := origin _ lookup
    obtain ⟨k,_,h'⟩ := List.mem_flatMap.mp member
    split at h' <;> try contradiction
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp h'
    cases eq
    cases WireEndpoint.key_injective (x := .rwgPdm k l) (y := .rwgPdm i j) key
    simpa only [List.mem_append,List.mem_map] using mem
  · intro i j v h
    change (EndpointMap.ofList (floorRows fab inv).reverse).lookup (.generator i j) = _ at h
    obtain ⟨e,member,key⟩ := origin _ h
    obtain ⟨k,_,h'⟩ := List.mem_flatMap.mp (List.mem_reverse.mp member)
    split at h' <;> try contradiction
    obtain ⟨⟨l,v'⟩,mem,eq⟩ := List.mem_map.mp h'
    cases eq
    cases WireEndpoint.key_injective (x := .generator k l) (y := .generator i j) key
    exact mem

end EntryState
end CatSeq
