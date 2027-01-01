import Ternary.AsphodelThirdConflict

/-! Supporting the central pair of changes. -/
namespace Ternary.AsphodelMiddle
open Cycle Lift
set_option maxHeartbeats 15540000
set_option maxRecDepth 15546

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
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
theorem common_corner (mb : b∈units L z)
    (al : tick L z l=1)
    (mk : b∈units L (child z k t)) (ml : b∈units L (child z l u)) :
    b∈units L (cross z k l t u) :=
  carry_letter mk (host al mb) (skip ml (host al mb) (child_axis ..))

theorem corner_clean (r0 : Firm L [k,l] z) (t u : Ink) :
    countAt L (cross z k l t u)≤2 :=
  r0.2 _ (((same [k,l] z).update (i:=k) (by simp) _).update (i:=l) (by simp) _)

end Ternary.AsphodelMiddle
