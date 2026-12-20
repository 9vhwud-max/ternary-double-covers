import Ternary.ForkCountMeet

/-! Excess congestion cost and the combined distinct-crossing test. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d}

noncomputable def gap (L : List (Box d)) (x : Window d) :=
  12 * lit L x + meet L x * deg L x - 7 * meet L x

private theorem nonneg (n t : Nat) (a : n ≤ t) :
    7 * n ≤ 12 * (if n = 0 then 0 else 1) + n*t := by
  have h := Nat.mul_le_mul_left n a
  by_cases u : 7 ≤ n
  · exact Nat.le_trans (Nat.mul_le_mul_right n u) (Nat.le_trans h (Nat.le_add_left _ _))
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem gap_zero (cov : Double L) (m : meet L x ≠ 0) :
    gap L x = 0 ↔ (meet L x = 3 ∨ meet L x = 4) ∧ meet L x = deg L x := by
  have a := meet_bound cov x
  unfold gap lit; rw [ite_eq_right m]
  have r := Nat.mul_le_mul_left (meet L x) a
  by_cases u : 7 ≤ meet L x
  · have := Nat.mul_le_mul_right (meet L x) u
    omega
  rcases (show meet L x=1 ∨ meet L x=2 ∨ meet L x=3 ∨ meet L x=4 ∨
      meet L x=5 ∨ meet L x=6 by omega)
    with e|e|e|e|e|e <;> rw [e] <;> omega

theorem pay (cov : Double L) (five : Five L) :
    10 * census 1 1 (marked L) + census 1 1 (gap L) ≤ 12 * census 1 1 (lit L) := by
  have e (y) : gap L y + 7 * meet L y = 12 * lit L y + meet L y * deg L y :=
    Nat.sub_add_cancel (nonneg _ _ (meet_bound cov y))
  have t := congrArg (census 1 1) (funext e)
  rw [census_add,census_add,census_mul,census_mul] at t
  obtain ⟨q,b⟩ := moments cov five
  unfold subtotal at b
  omega

theorem combined (cov : Double L) (five : Five L) :
    300 * 4^d + 5 * census 1 1 (cash L) + census 1 1 (tiedPay L) +
      6 * census 1 1 (gap L) ≤ 300 * (2^d * L.length) + 72 * census 1 1 (lit L) := by
  have := pay cov five
  have := joint_count cov five
  omega

theorem settle (cov : Double L) (five : Five L)
    (b : 72 * census 1 1 (lit L) ≤
      5 * census 1 1 (cash L) + census 1 1 (tiedPay L) + 6 * census 1 1 (gap L)) :
    2^d ≤ L.length := by
  have := combined cov five
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [← Nat.mul_pow,show 2*2=4 by decide]; omega

end Ternary.Active.Refine.Cascade.ForkCount
