import Ternary.AsphodelMoveCharge

/-! The collision charge at the two prescribed letters. -/
namespace Ternary.AsphodelLift
open Cycle Lift
set_option maxHeartbeats 15610000
set_option maxRecDepth 15616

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
open AsphodelMove
theorem clash (h : Double L) (p : Forward L (child z k t) z i j k)
    (r : Forward L (child z l u) z i j l)
    (sz : b∈units L z) (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (ci : dirty L i k l z=0) (cj : dirty L j k l z=0) (cc : blemish L k l z=0) :
    1≤strike L z i j k l t u := by
  apply Nat.le_of_not_gt
  intro no
  have e : Quiet L z i j k l t u := ⟨cc,ci,cj,by omega⟩
  obtain ⟨_,pk⟩ := p
  obtain ⟨_,pl⟩ := r
  obtain ⟨f,g⟩ := AsphodelMove.panels h e
  exact cannot h pk pl sz bk bl ci cj cc f g

end Ternary.AsphodelLift
