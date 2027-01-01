import Ternary.AsphodelTapTotal

/-! Read an active line from any selected receipt. -/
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
theorem slot_data (e : 0 < slot L R v k) :
    tick L v k=1 ∧ slot L R v k=1 ∧ latch L R k v=1 := by
  have t := tick_le L v k
  have a := slot_le L R v k
  have hk : axis v k≠none := by
    intro h
    simp [tick,h] at a
    omega
  rw [←AsphodelTap.at_letter hk]
  omega

theorem child_slot (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) (a : Ink) :
    slot L R (child v k a) k=latch L R k v := by
  have e : axis (child v k a) k≠none := by rw [child_axis]; simp
  rw [AsphodelTap.at_letter e,child,unchanged]

end Ternary.AsphodelSignal
