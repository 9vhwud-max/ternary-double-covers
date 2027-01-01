import Ternary.AsphodelOriginOrdinary

/-! Split the three exceptional costs. -/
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
noncomputable def exceptionCost (L : List (Box d)) (R q : Nat) : Charge d :=
  fun i k l z => pairCost L i k l z + dirty L i k l z + high L R q i k l z

theorem split_cost (L : List (Box d)) (R q : Nat) :
    triples (total3D (exceptionCost L R q)) =
      triples (total3D (pairCost L)) + triples (total3D (dirty L)) +
      triples (total3D (high L R q)) := by
  unfold triples total3D exceptionCost
  simp only [tally_add,sumI_add]

end Ternary.AsphodelSpill
