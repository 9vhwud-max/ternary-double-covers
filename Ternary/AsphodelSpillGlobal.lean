import Ternary.AsphodelSpillBreak

/-! The integrated exceptional budget for the selected rows. -/
namespace Ternary.AsphodelSpill
open Cycle Lift
set_option maxHeartbeats 15770000
set_option maxRecDepth 15776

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
open AsphodelFixed
open AsphodelRead
open AsphodelTransport
open AsphodelBalance
open AsphodelAlignment
open AsphodelLock
open AsphodelOrigin
/-- Global two-line bill, with no factor from the degrees of the two opening axes. -/
theorem exception_bound (h : Double L) (R q : Nat) :
    q*triples (total3D (exceptionCost L R q)) ≤
      q*(19*d^2*mass L + 16*d^3*haze L) + 512*(R+1)^2*d^2*haze L := by
  rw [split_cost,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left q (ordinary h)) (high_total L R q)

end Ternary.AsphodelSpill
