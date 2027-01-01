import Ternary.HemlockBoundCuts

/-! A normalized local square-zero operator. -/
namespace Ternary.HemlockGraph
open Cycle Lift
set_option maxHeartbeats 13050000
set_option maxRecDepth 13056

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
abbrev Letter := Option (Fin 3)
abbrev Band (n : Nat) := Win n → Bool

structure Gate where
  a : Bool
  b : Bool
  c : Bool
  l : Bool
  r : Bool
  deriving DecidableEq, Repr

abbrev Gates (n : Nat) := Word Gate n

def pay (g : Gate) (x y z : Bool) :=
  (g.a && x) ^^ (g.b && y) ^^ (g.c && z)

def send (g : Gate) : Letter → Bool
  | none => pay g true g.l g.r
  | some i => if i=0 then true else if i=1 then g.l else g.r

def collect (g : Gate) (f : Letter → Bool) :=
  pay g (f (some 0)) (f (some 1)) (f (some 2)) ^^ f none

theorem killed (g : Gate) : collect g (send g)=false := by
  change (pay g true g.l g.r ^^ pay g true g.l g.r)=false
  simp

end Ternary.HemlockGraph
