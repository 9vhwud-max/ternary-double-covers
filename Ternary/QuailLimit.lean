import Ternary.QuailLayers

/-! Closure of the sectional obstruction under linear certificates with rational coefficients. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


/-- The convention is b+p·x ≤ c+q·x. -/
def accepts (b : Nat) (p : Nat → Nat) (c : Nat) (q : Nat → Nat) :=
  b+dot9 p ≤ c+dot9 q

theorem affine_five (p q : Nat → Nat) (b c : Nat)
    (valid : ∀ L : List (Box 5), Double L → b + cost L p ≤ c + cost L q) :
    accepts (244944*b) (rise p) (244944*c) (rise q) := all_five p q b c valid

theorem volume_exact :
    accepts 0 (fun k => 2^k) (2*3^9) (fun _ => 0) ∧
    accepts (2*3^9) (fun _ => 0) 0 (fun k => 2^k) := by
  unfold accepts; decide +kernel

theorem plus {a b c d : Nat} {p q r s : Nat → Nat}
    (h : accepts a p b q) (g : accepts c r d s) :
    accepts (a+c) (fun k => p k+r k) (b+d) (fun k => q k+s k) := by
  simp only [accepts,dot9] at *; omega

theorem times {b c : Nat} {p q : Nat → Nat} (n : Nat) (h : accepts b p c q) :
    accepts (n*b) (fun k => n*p k) (n*c) (fun k => n*q k) := by
  have f (r : Nat → Nat) : dot9 (fun k => n*r k) = n*dot9 r := by
    unfold dot9; grind
  unfold accepts at *
  rw [f,f,← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left n h

theorem weaken {a b c d : Nat} {p q r s : Nat → Nat}
    (h : accepts a p b q) (u : c+b ≤ d+a) (v : ∀ k, k≤9 → r k+q k ≤ s k+p k) :
    accepts c r d s := by
  have := v 0 (by decide)
  have := v 1 (by decide)
  have := v 2 (by decide)
  have := v 3 (by decide)
  have := v 4 (by decide)
  have := v 5 (by decide)
  have := v 6 (by decide)
  have := v 7 (by decide)
  have := v 8 (by decide)
  have := v 9 (by decide)
  simp only [accepts,dot9] at *; omega

theorem limit507 {b c n : Nat} {p q : Nat → Nat}
    (h : accepts b p c q) (cap : ∀ k, k≤9 → q k ≤ n+p k) :
    b ≤ c + 507*n := by
  have r : accepts b (fun _ => 0) c (fun _ => n) :=
    weaken h (by omega) (fun k u => by have := cap k u; omega)
  simp only [accepts,dot9] at r
  omega

end Ternary.Quail
