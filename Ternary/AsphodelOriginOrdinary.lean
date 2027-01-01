import Ternary.AsphodelOriginRepeat

/-! Add the usual local cleanliness costs. -/
namespace Ternary.AsphodelOrigin
open Cycle Lift
set_option maxHeartbeats 15760000
set_option maxRecDepth 15766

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
theorem ordinary (h : Double L) :
    triples (total3D (pairCost L)) + triples (total3D (dirty L)) ≤
      19*d^2*mass L + 16*d^3*haze L := by
  rw [across_all]
  have e := Nat.mul_le_mul_left d (Goosefinch.scratch_bound h)
  have u := dirty_sum h
  grind

end Ternary.AsphodelOrigin
