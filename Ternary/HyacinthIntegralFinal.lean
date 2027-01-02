import Ternary.HyacinthIntegralEvery

/-! Optimal finite conversion to the nonisolated reciprocal profile. -/
namespace Ternary.HyacinthIntegral
open Cycle Lift
set_option maxHeartbeats 18320000
set_option maxRecDepth 18326

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
open HyacinthProfile
theorem integrated (t : Additive T) (p : Scale q m)
    (c : ∀ i, i≤m → Y*T (debit i)≤i*Z) :
    Y*(m+1)*T (credit q m)≤m*q*Z :=
  (every t p c (Nat.le_refl m)).2

theorem convert {E : Nat} (t : Additive T) (p : Scale q m)
    (c : ∀ i, i≤m → Y*T (debit i)≤i*Z)
    (e : q*E≤T (credit q m)) : Y*(m+1)*E≤m*Z := by
  have h := Nat.le_trans (Nat.mul_le_mul_left _ e) (integrated t p c)
  apply Nat.le_of_mul_le_mul_left _ p.1
  grind

end Ternary.HyacinthIntegral
