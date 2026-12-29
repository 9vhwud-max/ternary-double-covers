import Ternary.PochardSizes

/-! Any nonnegative weight on class sizes gives a valid flow inequality. -/
namespace Ternary.Pochard
open Lower Chart
set_option maxHeartbeats 4400000
set_option maxRecDepth 4406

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
theorem collect (L : List (Box d)) (w : Nat → Nat) :
    total L (fun b => w (size L b)*flux L b)=
      total L (fun c => size L c*w (size L c)*runoff L c) := by
  have t (b) : w (size L b)*flux L b=
      total L (fun c => w (size L b)*(memberOf b c*runoff L c)) := by
    rw [total_scale,flux]
  simp only [t]
  rw [switchSums L L (fun b c => w (size L b)*(memberOf b c*runoff L c))]
  have r (c) : total L (fun b => w (size L b)*(memberOf b c*runoff L c))=
      size L c*w (size L c)*runoff L c := by
    simp only [distribute L w _ c,total_scale]
    change w (size L c)*runoff L c*size L c=_
    ac_rfl
  simp only [r]

theorem weighted (h : CometCore.Twice L) (w : Nat → Nat) :
    2^d*total L (cost L w) ≤
      total L (fun c => size L c*w (size L c)*runoff L c) := by
  rw [←collect,←total_scale]
  apply total_le
  intro b _
  unfold cost
  split
  · next t =>
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Mountainjay.budget h t)
  simp

end Ternary.Pochard
