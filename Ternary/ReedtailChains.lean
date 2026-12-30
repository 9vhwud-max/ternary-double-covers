import Ternary.ReedtailMoments

/-! A linear width budget via the moments of the chains. -/
namespace Ternary.Reedtail
open Cycle Lift
set_option maxHeartbeats 6350000
set_option maxRecDepth 6356

variable {d : Nat}

theorem moment_bounds (n : Nat) :
    mom 1 (rows n) = 2^n ∧ mom 3 (rows n) = (1+3*n)*2^n ∧
    2^n + n * mom 0 (rows n) ≤ mom 2 (rows n) := by
  induction n with
  | zero => exact of_decide_eq_true rfl
  | succ n ih =>
    have ⟨b,c,e,f⟩ := all_mom (rows n)
    rw [rows, Nat.pow_succ]
    have k := Nat.mul_le_mul_left (n+1) b
    refine ⟨by omega,?_,?_⟩
    · rw [f, ih.1, ih.2.1]; grind
    · rw [e]; grind

private theorem length_bound (a l : Nat) :
    2*a*l^2 ≤ l^3 + a^2*l := by
  have b : 2*a*l ≤ l*l+a*a := by
    rcases Nat.le_total a l with h|h
    · obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]; grind
    · obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]; grind
  have := Nat.mul_le_mul_right l b
  grind

theorem tangent (W : Rows d) (a : Nat) :
    2*a*mom 2 W ≤ mom 3 W + a^2*mom 1 W := by
  induction W with
  | nil => simp [mom]
  | cons L W ih =>
    have b : 2*a*mom 2 [L] ≤ mom 3 [L] + a^2*mom 1 [L] := by
      cases L with
      | nil => simp [mom]
      | cons x l =>
        simpa [mom] using length_bound a (l.length+1)
    rw [mom_cons 2, mom_cons 3, mom_cons 1, Nat.mul_add, Nat.mul_add (a^2)]
    omega

/-- The chains supply a partial injection missing at most one cell in q. -/
theorem concentration {q : Nat} (hq : 1 ≤ q) {n : Nat} (hn : n=3*q^2) :
    q*mom 0 (rows n) ≤ 2^n := by
  have ⟨u,v,w⟩ := moment_bounds n
  have k := Nat.le_trans (Nat.mul_le_mul_left (2*(3*q)) w) (tangent (rows n) (3*q))
  rw [u,v] at k
  have m : 2^n ≤ q*2^n := by simpa using Nat.mul_le_mul_right (2^n) hq
  have e : 0 < 6*n := by
    have : 0 < q^2 := Nat.pow_pos hq
    omega
  apply Nat.le_of_mul_le_mul_left _ e
  have e₁ : 2*(3*q)*(2^n+n*mom 0 (rows n)) =
      6*q*2^n+6*n*(q*mom 0 (rows n)) := by grind
  have e₂ : (1+3*n)*2^n+(3*q)^2*2^n = 2^n+6*n*2^n := by
    rw [hn]
    grind
  rw [e₁,e₂] at k
  rw [Nat.mul_assoc 6 q] at k
  omega

end Ternary.Reedtail
