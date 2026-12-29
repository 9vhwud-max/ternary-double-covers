import Ternary.ShorelarkAtBox

/-! Sum independent vertex prices before using the penalty. -/
namespace Ternary.Shorelark
open Lower Chart
set_option maxHeartbeats 4520000
set_option maxRecDepth 4526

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
open Seagull
variable {f : Nat → Nat} {a0 : Nat}
theorem sum_entropy (L : List (Box d)) :
    total L (fun b => localEntropy b L)=duos L entropy := by
  have v (b : Box d) : entropyAt b b=0 := by simp [entropyAt,Whipbird.loop_depth]
  unfold localEntropy
  rw [Tuftedduck.aggregate L entropyAt,funext v,total_const,Nat.zero_mul,Nat.zero_add]
  rfl

theorem sum_degree (L : List (Box d)) :
    total L (degree L)=2*CometInd.edges L := by
  have z (b : Box d) (u : b∈L) : total L (adj b)=1+degree L b := by
    have v : adj b b=1 := by simp [adj,clique (b:=b) rfl]
    have t := member (adj b) u
    rw [v] at t
    unfold degree;omega
  have s := Waterthrush.index L
  rw [Sittella.sum_eq z,total_plus,total_const] at s
  have v (b : Box d) : adj b b=1 := by simp [adj,clique (b:=b) rfl]
  rw [funext v,total_const] at s
  omega

theorem aggregate (h : CometCore.Twice L) (g : Fits a0 f) :
    6*a0*CometCore.weight L ≤
      2^d*total L (fun b => f (degree L b))+a0*duos L penalty := by
  have s := total_le L _ _ (fun _ u => at_box h g u)
  rw [total_scale,total_plus,total_const,sum_entropy,total_scale] at s
  have w := Nat.mul_le_mul_left a0 (Booby.weighted h)
  grind

theorem pure (h : CometCore.Twice L) (v : Booby.Pure L) (g : Fits a0 f) :
    6*a0*CometCore.weight L ≤ 2^d*total L (fun b => f (degree L b)) := by
  have t := aggregate h g
  rwa [Booby.no_penalty v,Nat.mul_zero,Nat.add_zero] at t

end Ternary.Shorelark
