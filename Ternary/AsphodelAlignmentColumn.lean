import Ternary.AsphodelBalanceDouble

/-! Add the two paths before summing over the second column. -/
namespace Ternary.AsphodelAlignment
open Cycle Lift
set_option maxHeartbeats 15740000
set_option maxRecDepth 15746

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
noncomputable def toll (L : List (Box d)) (R : Nat) (z : Window d) (i j k l : Fin d) :=
  path L R i j k l z + path L R i j l k z

noncomputable def strain (L : List (Box d)) (R : Nat) : Charge d :=
  fun i k l z => sumI (fun j => toll L R z i j k l)

theorem strain_at (L : List (Box d)) (R : Nat) (i k l : Fin d) :
    total3D (strain L R) i k l = sumI (fun j => twoWay L R i j k l) := by
  unfold total3D strain toll twoWay routeSum
  simp only [tally_axes,tally_add]

end Ternary.AsphodelAlignment
