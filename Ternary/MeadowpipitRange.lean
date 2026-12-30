import Ternary.BrowncapIterate

/-! Uniform availability above a dimension threshold. -/
namespace Ternary.Meadowpipit
open Cycle Lift
set_option maxHeartbeats 6500000
set_option maxRecDepth 6506

open Browncap Kingrail

def After (K c x : Nat) := ∀ n, c*K*K ≤ n → AtMost (2*K) x n

theorem doubled (n : Nat) : Realized n (2^n+2^n) := by
  rw [←Nat.two_mul]
  exact trivial_cover n

theorem base : After 2 1379 90 := by
  intro n _
  exact ⟨_,doubled n,Nat.mul_le_mul_right _ (by decide : 16*(2*2)≤90)⟩

theorem shift {K : Nat} (a : After K 5516 45) : After (2*K) 1379 90 := by
  intro n h
  have u : 5516*K*K = 1379*(2*K)*(2*K) := by grind
  obtain ⟨e,f,k⟩ := a n (by rw [u]; exact h)
  refine ⟨e,f,?_⟩
  calc
    _ = 2*(16*(2*K)*e) := by grind
    _ ≤ 2*(45*2^n) := Nat.mul_le_mul_left _ k
    _ = _ := by grind

end Ternary.Meadowpipit
