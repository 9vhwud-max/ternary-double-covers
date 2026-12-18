import Ternary.StepPrice
import Ternary.Certificate

/-! Sharp lower envelopes of the two local-pricing rules through rank eight.
For k>0 the tests use the three most balanced positive integers with sum
2k+1. For the linear majorant, combining the tests with reciprocal weights
cancels the multiplier. For a general endpoint price, the same triple is
admissible and each endpoint of productivity r costs at most S/r. -/
namespace Ternary.Chart.Step

private theorem ranks {k : Nat} (h : k ≤ 8) :
    k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega

theorem majorant_floor {d : Nat} (s : Majorant d) (t k : Nat)
    (ht : t ≤ d) (hk : k ≤ d) (small : k ≤ 8) :
    25200*s.F t + s.F (t+1)*score k ≤ 840*s.K k t := by
  have cap (r : Nat) (hr : r ≤ k) := s.localCap t k r r ht hk (Nat.le_refl _) hr
  rcases ranks small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show score 0 = 0 by rfl]
    have := cap 0 (by decide)
    omega
  · rw [show score 1 = 8400 by rfl]
    have := cap 1 (by decide)
    omega
  · rw [show score 2 = 12600 by rfl]
    have := cap 1 (by decide)
    have := cap 2 (by decide)
    omega
  · rw [show score 3 = 18900 by rfl]
    have := cap 2 (by decide)
    have := cap 3 (by decide)
    omega
  · rw [show score 4 = 25200 by rfl]
    have := cap 3 (by decide)
    omega
  · rw [show score 5 = 30240 by rfl]
    have := cap 3 (by decide)
    have := cap 4 (by decide)
    omega
  · rw [show score 6 = 36000 by rfl]
    have := cap 4 (by decide)
    have := cap 5 (by decide)
    omega
  · rw [show score 7 = 42000 by rfl]
    have := cap 5 (by decide)
    omega
  · rw [show score 8 = 47250 by rfl]
    have := cap 5 (by decide)
    have := cap 6 (by decide)
    omega

theorem endpoint_floor (F S k : Nat) (p : Nat → Nat) (small : k ≤ 8)
    (cost : ∀ r, 1 ≤ r → r ≤ k → r*p r ≤ S)
    (paid : ∀ x y z, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ k → y ≤ k → z ≤ k →
      x+y+z ≤ 2*k+1 → 50400*F ≤ 2*(p x + p y + p z)) :
    F*score k ≤ S := by
  rcases ranks small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show score 0 = 0 by rfl]
    omega
  · rw [show score 1 = 8400 by rfl]
    have := paid 1 1 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 1 (by decide) (by decide)
    omega
  · rw [show score 2 = 12600 by rfl]
    have := paid 1 2 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 1 (by decide) (by decide)
    have := cost 2 (by decide) (by decide)
    omega
  · rw [show score 3 = 18900 by rfl]
    have := paid 2 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 2 (by decide) (by decide)
    have := cost 3 (by decide) (by decide)
    omega
  · rw [show score 4 = 25200 by rfl]
    have := paid 3 3 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 3 (by decide) (by decide)
    omega
  · rw [show score 5 = 30240 by rfl]
    have := paid 3 4 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 3 (by decide) (by decide)
    have := cost 4 (by decide) (by decide)
    omega
  · rw [show score 6 = 36000 by rfl]
    have := paid 4 4 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 4 (by decide) (by decide)
    have := cost 5 (by decide) (by decide)
    omega
  · rw [show score 7 = 42000 by rfl]
    have := paid 5 5 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 5 (by decide) (by decide)
    omega
  · rw [show score 8 = 47250 by rfl]
    have := paid 5 6 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have := cost 5 (by decide) (by decide)
    have := cost 6 (by decide) (by decide)
    omega

end Ternary.Chart.Step
