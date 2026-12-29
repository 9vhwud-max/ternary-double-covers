import Ternary.RedshankShort

/-! A uniform price table for the residual cost of each external incidence. -/
namespace Ternary.Redshank
open Lower Chart
set_option maxHeartbeats 4410000
set_option maxRecDepth 4416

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
def Fits (w : Nat → Nat) (k : Nat) :=
  w 1≤k+1 ∧ ∀ n : Nat, 2≤n → n*w n≤k+2

theorem toll (h : CometCore.Twice L) (u : b∈L) (v : c∈L)
    {w : Nat → Nat} (t : Fits w k) :
    Pochard.size L b*w (Pochard.size L b)*spill b c ≤
      2^d*remote b c+k*spill b c := by
  by_cases z : 2≤Pochard.size L b
  · have a := Nat.mul_le_mul_right (spill b c) (t.2 _ z)
    rw [Nat.add_mul] at a
    have := double_price h u v z
    omega
  rcases (show Pochard.size L b=0 ∨ Pochard.size L b=1 by omega) with e|e
  · simp [e]
  rw [e,Nat.one_mul]
  have a := Nat.mul_le_mul_right (spill b c) t.1
  rw [Nat.add_mul,Nat.one_mul] at a
  have := single_price b c
  omega

theorem class_bill (h : CometCore.Twice L) {w : Nat → Nat} (t : Fits w k) :
    2^d*total L (Pochard.cost L w) ≤
      2^d*total L (fun b => total L (remote b))+k*total L (runoff L) := by
  apply Nat.le_trans (Pochard.weighted h w)
  rw [←total_scale,←total_scale,←total_plus]
  apply total_le
  intro b u
  have m := total_le L _ _ (fun c v => toll h u v t)
  rw [total_plus,total_scale,total_scale,total_scale] at m
  exact m

end Ternary.Redshank
