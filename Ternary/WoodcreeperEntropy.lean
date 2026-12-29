import Ternary.WoodcreeperSlack

/-! Keep the tangent slack before summation over the exact double cover. -/
namespace Ternary.Woodcreeper
open Lower Chart
set_option maxHeartbeats 4460000
set_option maxRecDepth 4466

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Skuabird
theorem total_slack (L : List (Box d)) :
    4*duos L entropy+duos L slack=4*duos L ends+2*(2^d*duos L adj) := by
  induction L with
  | nil => simp [duos]
  | cons b A j =>
    have u (A : List (Box d)) :
        4*total A (entropy b)+total A (slack b)=
          4*total A (ends b)+2*(2^d*total A (adj b)) := by
      rw [←total_scale,←total_plus,←total_scale,←total_scale,←total_scale,←total_plus]
      exact Sittella.sum_eq (fun c _ => exact_edge b c)
    have v := u A
    rw [duos,duos,duos,duos,Nat.mul_add (2^d)]
    omega

theorem credit (h : Double L) :
    24*4^d+duos L slack ≤ 2*(2^d*(8*L.length+CometInd.edges L))+4*duos L penalty := by
  have v := total_slack L
  rw [endsTotal h] at v
  have u := Turnstone.weighted h
  rw [CometInd.edges,Nat.mul_add,Nat.mul_left_comm (2^d) 8]
  omega

theorem mixed (h : DawnMix.Mixed A M) :
    12*4^d ≤ 2^d*(8*A.length+CometInd.edges A+12*M.length)+
      2*duos (copies A M) penalty := by
  have a := cover h
  have t := credit a
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (a p)
  rw [Skuabird.length,Skuabird.edge_sum f] at t
  have g := copies_slack A M
  grind

end Ternary.Woodcreeper
