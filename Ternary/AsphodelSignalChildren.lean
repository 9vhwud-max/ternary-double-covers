import Ternary.AsphodelSignalSource

/-! The request transfers to all three children. -/
namespace Ternary.AsphodelSignal
open Cycle Lift
set_option maxHeartbeats 15670000
set_option maxRecDepth 15676

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
open AsphodelMove (strike)
open AsphodelClash (localized)
open scoped Classical
open Tigerfinch Grayhood Topaza
open AsphodelLow
open AsphodelTap
theorem latch_bit (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :
    latch L R k v≤1 := by
  rw [←child_slot L R k v 0]
  exact Nat.le_trans (slot_le ..) (tick_le ..)

theorem full (e : latch L R k v=1) (a : Ink) :
    tick L (child v k a) k=1 := by
  have p := slot_le L R (child v k a) k
  rw [child_slot,e] at p
  exact Nat.le_antisymm (tick_le ..) p

end Ternary.AsphodelSignal
