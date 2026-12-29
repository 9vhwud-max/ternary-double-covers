import Ternary.SkuabirdMixed

/-! Adding a repeated pair costs at most two tariffs evaluated at size two. -/
namespace Ternary.Reedbunting
open Lower Chart
set_option maxHeartbeats 4450000
set_option maxRecDepth 4456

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
theorem survives (h : OpenClass L a) (b : Box d) : OpenClass (b::L) a := by
  obtain ⟨c,u,v,w,i,j,t⟩ := h
  exact ⟨c,List.mem_cons_of_mem _ u,v,w,List.mem_cons_of_mem _ i,j,t⟩

theorem monotone (L : List (Box d)) (k : Nat) (a b : Box d) :
    exempt k (b::L) a ≤ exempt k L a := by
  by_cases z : OpenClass L a
  · simp [exempt,z,survives z]
  simp only [exempt,Heronbill.tariff,Pochard.size,total_cons,z,ite_false]
  split <;> omega

theorem pair (b : Box d) (L : List (Box d)) (k : Nat) :
    exemptions k (b::b::L) ≤ exemptions k L+2*(k-2) := by
  have t := total_le L _ _ (fun a _ => Nat.le_trans
    (monotone (b::L) k a b) (monotone L k a b))
  have g : exempt k (b::b::L) b ≤ k-2 := by
    simp only [exempt,Heronbill.tariff,Pochard.size,total_cons,memberOf,ite_true]
    split <;> omega
  rw [exemptions,exemptions,total_cons,total_cons]
  omega

theorem charges (A M : List (Box d)) (k : Nat) :
    exemptions k (copies A M) ≤ exemptions k A+2*(k-2)*M.length := by
  induction M with
  | nil => simp [copies]
  | cons b M j =>
    rw [copies,List.length_cons,Nat.mul_succ]
    have := pair b (copies A M) k
    omega

end Ternary.Reedbunting
