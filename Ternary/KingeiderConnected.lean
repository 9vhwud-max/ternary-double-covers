import Ternary.KingeiderJoint

/-! Connected ordinary intersection graphs and unrestricted mixed degree thresholds. -/
namespace Ternary.Kingeider
open Lower Chart
set_option maxHeartbeats 4470000
set_option maxRecDepth 4476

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
theorem degree (h : DawnMix.Mixed A M) (l : Limited A k)
    (u : (1+4*k)*CometInd.edges A≤(4+10*k)*A.length) :
    2^d≤A.length+M.length := by
  have t := Kingeider.interpolate h l
  have s := Nat.mul_le_mul_left (2^d) u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<12+18*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem pure (h : DawnMix.Mixed A M)
    (l : ∀ b∈A, ∀ c∈A, live b c → key b=key c)
    (u : CometInd.edges A≤4*A.length) : 2^d≤A.length+M.length := by
  have p : Limited A 0 := Frogmouth.limit_of_sides fun b v c w i z =>
    False.elim (Heronbill.one_type (l b v c w i) z)
  exact Kingeider.degree h p (by omega)

theorem connected (h : DawnMix.Mixed A M) (g : JoinedGraph A)
    (u : 17*CometInd.edges A≤43*A.length) : 2^d≤A.length+M.length := by
  by_cases t : AllOpen A
  · exact Reedbunting.opened h t u
  exact Kingeider.pure h (fun b v c w _ => one_key g t b v c w) (by omega)

theorem universal (h : DawnMix.Mixed A M)
    (u : (1+4*(d-1))*CometInd.edges A≤(4+10*(d-1))*A.length) :
    2^d≤A.length+M.length :=
  Kingeider.degree h (Frogmouth.limit_of_sides fun _ _ _ _ _ p => by
    have := Frogmouth.mixed_common p;omega) u

end Ternary.Kingeider
