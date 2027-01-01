import Ternary.AsphodelBoardSplit

/-! Activity gives a receipt line. -/
namespace Ternary.AsphodelLetter
open Cycle Lift
set_option maxHeartbeats 16570000
set_option maxRecDepth 16576

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
theorem as_live (g : Upright L) (p : On L v i) : live L v i=1 := by
  let c := put v i none
  have hc : axis c i=none := axis_put_self _ _ _
  have hz : units L c=[] := List.length_eq_zero_iff.mp (On.empty g p)
  have e := deg_sum _ _ (edge_pair L c i)
  have mass (a : Ink) : (sliceEdges (edges L c i) i a).length=2 := by
    rw [← child_edges L c hz i hc]
    have h : child c i a=child v i a := by unfold c child;rw [put_twice]
    rw [h]
    exact (g.face v i p.odd).2 a
  have eq : (edges L c i).length=3 := by
    simp only [mass] at e
    omega
  simp only [live,p.letter,ite_false]
  change (if (units L c).length=0 then (edges L c i).length%2 else 0)=1
  simp [hz,eq]

end Ternary.AsphodelLetter
