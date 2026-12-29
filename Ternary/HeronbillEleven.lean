import Ternary.HeronbillExempt

/-! A class-size cutoff of eleven gives a fixed gain above average degree five. -/
namespace Ternary.Heronbill
open Lower Chart
set_option maxHeartbeats 4420000
set_option maxRecDepth 4426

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
theorem general (h : Double L) {r : Nat} (t : Redshank.Fits (tariff r) k) :
    27*k*2^d + r*L.length ≤
      (1+12*k)*L.length+(1+3*k)*(2*CometInd.edges L)+exemptions r L := by
  have a := ceiling (Sandgrouse.partial_of_full h) t
  have s := Nat.mul_le_mul_left k (actual h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add (2^d),Nat.mul_left_comm (2^d) _ (2^d),←Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem eleven : Redshank.Fits (tariff 11) 28 := by
  refine ⟨by decide,?_⟩
  intro n v
  by_cases z : 11≤n
  · simp [tariff,Nat.sub_eq_zero_of_le z]
  have s : ∀ l : Fin 11, l.val*tariff 11 l.val≤30 := by decide
  exact s ⟨n,by omega⟩

theorem threshold (h : Double L) :
    756*2^d ≤ 326*L.length+170*CometInd.edges L+exemptions 11 L := by
  have := general h eleven
  omega

theorem sufficient (h : Double L)
    (u : 170*CometInd.edges L+exemptions 11 L ≤ 430*L.length) : 2^d≤L.length := by
  have := Heronbill.threshold h
  omega

end Ternary.Heronbill
