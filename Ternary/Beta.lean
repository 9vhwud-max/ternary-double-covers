import Ternary.LayerDefs

/-!
Integral moments for the layer barrier. Remove the factors indexed by
`t,...,t+r` from a common denominator rather than dividing in ℕ.
-/
namespace Ternary.Chart

private def factors (t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (4*t+9) * factors (t+1) n

private theorem factors_pos (t n : Nat) : 0 < factors t n := by
  induction n generalizing t with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) (ih _)

private theorem factors_split (t m n : Nat) :
    factors t (m+n) = factors t m * factors (t+m) n := by
  induction m generalizing t with
  | zero => simp [factors]
  | succ m ih =>
    rw [Nat.succ_add, factors, factors, ih, Nat.mul_assoc,
        show t+1+m = t+(m+1) by omega]

private def rising : Nat → Nat
  | 0 => 18
  | r+1 => (4*r+4) * rising r

private def moment (d : Nat) : Nat → Nat → Nat → Nat
  | 0, t, r => factors 0 t * rising r * factors (t+r+1) (d-(t+r))
  | k+1, t, r => 2 * moment d k t r + moment d k t (r+1)

private theorem moment_split (d k t r : Nat) (h : k+t+r < d) :
    moment d k (t+1) r + moment d k t (r+1) = moment d k t r := by
  induction k generalizing t r with
  | zero =>
    simp only [moment, rising]
    rw [factors_split 0 t 1, Nat.zero_add, factors, factors]
    rw [show d-(t+r) = (d-(t+r+1))+1 by omega, factors,
        show t+1+r = t+r+1 by omega, show t+(r+1) = t+r+1 by omega]
    grind
  | succ k ih =>
    simp only [moment]
    have a := ih t r (by omega)
    have b := ih t (r+1) (by omega)
    omega

theorem beta_exists (d : Nat) : ∃ (D : Nat) (h : Nat → Nat → Nat),
    0 < D ∧ (∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D) ∧
    (∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t) := by
  refine ⟨factors 0 (d+1), fun k t => moment d k t 0, factors_pos _ _, ?_, ?_⟩
  · intro t ht
    change (4*t+9)*moment d 0 t 0 = _
    rw [show d+1 = t + ((d-t)+1) by omega, factors_split, Nat.zero_add, factors,
        moment, rising]
    grind
  · intro k t h
    change moment d k (t+1) 0 + moment d (k+1) t 0 = 3*moment d k t 0
    rw [moment]
    have hs := moment_split d k t 0 h
    omega

end Ternary.Chart
