import Ternary.ReedbuntingMixed

/-! A duplicated mask saves ten units of tangent slack. -/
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
noncomputable def slack (b c : Box d) : Nat :=
  4*ends b c+2*(2^d*adj b c)-4*entropy b c

theorem exact_edge (b c : Box d) :
    4*entropy b c+slack b c=4*ends b c+2*(2^d*adj b c) := by
  rw [slack,Nat.add_sub_of_le (Turnstone.rate b c)]

theorem whole (b : Box d) : slack b b=10*2^d := by
  have t : headcount b b=2^d := by simp only [headcount,on_self,odd_count]
  have z : adj b b=1 := by simp [adj,clique (b:=b) rfl]
  rw [slack,entropy,Whipbird.loop_depth,ends,t,z]
  omega

theorem copies_slack (A M : List (Box d)) :
    10*(2^d*M.length)≤duos (copies A M) slack := by
  induction M with
  | nil => simp
  | cons b M j =>
    rw [copies,duos,total_cons,whole,duos,List.length_cons,Nat.mul_succ]
    omega

end Ternary.Woodcreeper
