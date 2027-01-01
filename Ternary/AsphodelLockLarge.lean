import Ternary.AsphodelLockThreshold

/-! All excessive depths at once. -/
namespace Ternary.AsphodelLock
open Cycle Lift
set_option maxHeartbeats 15750000
set_option maxRecDepth 15756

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
theorem high_total (L : List (Box d)) (R q : Nat) :
    q*triples (total3D (high L R q)) ≤ 512*(R+1)^2*d^2*haze L := by
  apply Nat.le_trans _ (strain_total L R)
  rw [←triple_mul]
  apply triple_mono
  intro i k l
  unfold total3D
  rw [←tally_mul]
  apply census_mono
  intro z
  exact beyond (strain L R i k l z) q

end Ternary.AsphodelLock
