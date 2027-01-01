import Ternary.AsphodelLockLarge

/-! Each moving pair is tested once per column. -/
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
noncomputable def pairCost (L : List (Box d)) : Charge d :=
  fun _ k l z => blemish L k l z

theorem across_all (L : List (Box d)) :
    triples (total3D (pairCost L))=d*Goosefinch.scratches L := by
  unfold Goosefinch.scratches rowLoss triples total3D pairCost
  simp only [tally_axes,axes_const]

end Ternary.AsphodelOrigin
