import Ternary.LantanaCouponPower

/-! The schedule is admissible for a single label with zero allowance. -/
namespace Ternary.LantanaCoupon
open Cycle Lift
set_option maxHeartbeats 19900000
set_option maxRecDepth 19906

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio

theorem admit_plan (hc : 2≤c) (n : Nat) : enough c (plan c n) 1 0 :=
  plan_gate hc n 1 0 (by rw [Nat.mul_zero]; decide)

theorem standard (n : Nat) :
    KolkwitziaBlend.Rule (n+1) (2*ratio 2 n) (LantanaBound.factor 2 (plan 2 n) 1) := by
  have a := LantanaLadder.binary (admit_plan (by decide : 2≤2) n)
  rw [plan_length,plan_power] at a
  exact a

end Ternary.LantanaCoupon
