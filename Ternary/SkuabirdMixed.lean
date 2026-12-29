import Ternary.SkuabirdRemoval

/-! The average-degree five criterion with masks counted just once. -/
namespace Ternary.Skuabird
open Lower Chart
set_option maxHeartbeats 4440000
set_option maxRecDepth 4446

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
theorem mixed_five (h : DawnMix.Mixed A M) :
    9*2^d≤2*CometInd.edges A+4*A.length+9*M.length := by
  have g := cover h
  have u := average g (reserve A M)
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (g p)
  rw [Skuabird.length,Skuabird.edge_sum f] at u
  omega

theorem mixed_bound (h : DawnMix.Mixed A M)
    (u : 2*CometInd.edges A≤5*A.length) : 2^d≤A.length+M.length := by
  have := mixed_five h
  omega

theorem deficit (h : DawnMix.Mixed A M) (u : A.length+M.length+k≤2^d) :
    5*A.length+9*k≤2*CometInd.edges A := by
  have := mixed_five h
  omega

end Ternary.Skuabird
