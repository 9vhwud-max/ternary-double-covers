import Ternary.AsphodelReadPath

/-! Both source costs are dominated, with arbitrary source letters. -/
namespace Ternary.AsphodelRead
open Cycle Lift
set_option maxHeartbeats 15710000
set_option maxRecDepth 15716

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
theorem both_paths (i0 : latch L R i (child z k t)=1)
    (i1 : latch L R i (child z l u)=1) (k0 : latch L R k z=1) (l0 : latch L R l z=1)
    (j : Fin d) :
    strike L z i j k l t u ≤ path L R i j k l z + path L R i j l k z :=
  Nat.add_le_add (carry k0 i0 j l) (carry l0 i1 j k)

end Ternary.AsphodelRead
