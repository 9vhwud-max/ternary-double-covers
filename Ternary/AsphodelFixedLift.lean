import Ternary.AsphodelFixedSingle

/-! Dominate any specified source by resampling. -/
namespace Ternary.AsphodelFixed
open Cycle Lift
set_option maxHeartbeats 15700000
set_option maxRecDepth 15706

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
open AsphodelSignal
open AsphodelSameAtom
open AsphodelProfile
theorem lift_at (L : List (Box d)) (R : Nat) (k : Fin d) (F : Weight d)
    (z : Window d) (t : Ink) :
    latch L R k z * F (child z k t) ≤ latch L R k z * inflate k F z := by
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (one3 (fun w => F (child z k w)) t) (Nat.le_add_left ..)

end Ternary.AsphodelFixed
