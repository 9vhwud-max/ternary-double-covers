import Ternary.LantanaEaseShort

/-! Evaluate the shorter schedule and compare it with the regular one. -/
namespace Ternary.LantanaChain
open Cycle Lift
set_option maxHeartbeats 19920000
set_option maxRecDepth 19926

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase

def degreeAt (c n : Nat) := (LantanaRatio.loadAt c n+1)*(2*ratio c n)

theorem short_power (c n : Nat) :
    LantanaBound.power (short c n) = degreeAt c n := by
  rw [LantanaEase.short,LantanaBound.power,plan_power,degreeAt]

theorem degree_le (hc : 2≤c) (n : Nat) : degreeAt c n≤2*ratio c (n+1) := by
  have e : LantanaRatio.loadAt c n+1≤oddWidth (LantanaRatio.loadAt c n) := by
    have a := load_large hc n
    unfold oddWidth
    omega
  rw [degreeAt,ratio]
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  unfold LantanaRatio.loadAt
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.LantanaChain
