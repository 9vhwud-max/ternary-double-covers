import Ternary.AsphodelSameAtomShift

/-! Charge a resampling against the selected line bound. -/
namespace Ternary.AsphodelSameAtom
open Cycle Lift
set_option maxHeartbeats 15680000
set_option maxRecDepth 15686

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
theorem through (L : List (Box d)) (R : Nat) (f : Weight d) :
    sumI (fun k => Brant.tally (fun v => latch L R k v * inflate k f v)) ≤
      4*((R+1)*Brant.tally f) := by
  simp only [slide,sumI_mul]
  apply Nat.mul_le_mul_left
  rw [←tally_axes (fun v k => latch L R k v * f v),←tally_mul]
  apply census_mono
  intro v
  rw [axis_mul]
  exact Nat.mul_le_mul_right _ (AsphodelTap.budget L R v)

end Ternary.AsphodelSameAtom
