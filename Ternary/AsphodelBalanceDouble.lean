import Ternary.AsphodelBalanceSingle

/-! Pay for either of the two source slices. -/
namespace Ternary.AsphodelBalance
open Cycle Lift
set_option maxHeartbeats 15730000
set_option maxRecDepth 15736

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
noncomputable def twoWay (L : List (Box d)) (R : Nat) : Quad d :=
  fun i j k l => routeSum L R i j k l + routeSum L R i j l k

theorem gross (L : List (Box d)) (R : Nat) :
    quads (twoWay L R) ≤ 512*(R+1)^2*d^2*haze L := by
  unfold twoWay
  rw [quad_add,shuffle2 (routeSum L R)]
  have := path_total L R
  grind

end Ternary.AsphodelBalance
