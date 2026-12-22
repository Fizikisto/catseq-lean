import RTMQ.Spec.CohNode
namespace RTMQ.Spec
-- Master §GPIO Subsystem and RWG §GPIO / §RF Subsystem.
structure ObsEvent where
  cycle : Nat
  addr : CsrAddr
  (mask value : Word)
  bank : Option Nat := none
  deriving DecidableEq
structure Gpio where
  ttl : Word := 0
  dio : Vector Word 4 := .replicate 4 0
  extTtlIn : Nat → Word := fun _ => 0
  trace : List ObsEvent := [] -- newest commit first
def recordCommit (trace : List ObsEvent) (event : ObsEvent) : Option (List ObsEvent) := do
  guard (trace.head?.map ObsEvent.cycle != some event.cycle)
  return event :: trace
def gpioGet (s : CoreState) (g : Gpio) (a : CsrAddr) (trigger : Bool) : Option Word := do
  if a == dioAddr then return ← g.dio[bank s a]?
  guard (a == ttlAddr)
  if !trigger then return g.ttl
  let dir := g.dio.getD 0 0
  return (g.ttl &&& ~~~dir) ||| ((g.extTtlIn s.wallClock ^^^ g.dio.getD 1 0) &&& dir)
def gpioPut (s : CoreState) (g : Gpio) (a : CsrAddr) (m v pins owned : Word) : Option Gpio := do
  guard (v &&& ~~~pins == 0)
  if a == dioAddr then
    let b := bank s a
    guard (b < 4)
    if pins == -1 && b == 0 then
      guard ((List.range 4).all fun j => [0,255].contains ((v >>> (8*j)) &&& 255))
    return {g with dio := g.dio.set! b v}
  guard (a == ttlAddr && (g.ttl ^^^ v) &&& g.dio.getD 0 0 == 0 && v &&& owned == 0)
  return {g with ttl := v, trace := ← recordCommit g.trace ⟨s.wallClock,a,m,v,none⟩}
end RTMQ.Spec
