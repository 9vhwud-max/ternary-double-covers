import Ternary.Marginal

/-! A four-entry integer form of Hölder's inequality. -/
namespace Ternary.Projection
open Lower

def four (f : Cut → Nat) := f none + f (some 0) + f (some 1) + f (some 2)

private theorem young (a b n : Nat) : (n+1)*a*b^n ≤ a^(n+1)+n*b^(n+1) := by
  have sq : 2*a*b ≤ a*a+b*b := by
    rcases Nat.le_total a b with h|h <;>
      obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h <;> rw [hc] <;> grind
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_left a ih
    have h2 := Nat.mul_le_mul_left ((n+1)*b^n) sq
    rw [Nat.pow_succ a n, Nat.pow_succ b n] at h1
    rw [Nat.pow_succ a (n+1),Nat.pow_succ b (n+1),Nat.pow_succ a n,Nat.pow_succ b n]
    grind

private theorem one {n D w x y : Nat} (hn : 1 ≤ n) (W X : Nat)
    (he : D*w^(n+1) ≤ x^n*y) :
    D*((n+1)*w*W^n*X) ≤ D*n*x*W^(n+1) + y*X^(n+1) := by
  by_cases hx : x = 0
  · rw [hx, Nat.zero_pow hn,Nat.zero_mul] at he
    rcases Nat.eq_zero_of_le_zero he |> Nat.mul_eq_zero.mp with hd|hw
    · simp [hd]
    · have : w = 0 := by
        apply Classical.byContradiction
        intro h
        have := Nat.pow_pos (show 0 < w by omega) (n:=n+1)
        omega
      simp [this]
  have h := Nat.mul_le_mul_left D (young (w*X) (x*W) n)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_succ x n] at h
  have hs := Nat.mul_le_mul_right (X^(n+1)) he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < x by omega) (n:=n))
  grind

theorem holder {n D : Nat} (hn : 1 ≤ n) (w x y : Cut → Nat)
    (he : ∀ v, D * w v ^ (n+1) ≤ x v ^ n * y v) :
    D * four w ^ (n+1) ≤ four x ^ n * four y := by
  by_cases hx : four x = 0
  · have hz (v : Cut) (h : x v = 0) : D = 0 ∨ w v = 0 := by
      have hs := he v
      rw [h, Nat.zero_pow hn, Nat.zero_mul] at hs
      rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hs) with h|h
      · exact .inl h
      right
      exact Classical.byContradiction (fun e => by
        have := Nat.pow_pos (show 0 < w v by omega) (n:=n+1)
        omega)
    unfold four at hx
    by_cases hd : D = 0
    · simp [hd]
    have hw : four w = 0 := by
      have := hz none (by omega)
      have := hz (some 0) (by omega)
      have := hz (some 1) (by omega)
      have := hz (some 2) (by omega)
      unfold four; omega
    simp [hw]
  have hv (v : Cut) := one hn (four w) (four x) (he v)
  have sum : D*((n+1)*four w*four w^n*four x) ≤
      D*n*four x*four w^(n+1) + four y*four x^(n+1) := by
    have := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (hv none) (hv (some 0))) (hv (some 1))) (hv (some 2))
    unfold four at *
    grind
  rw [Nat.pow_succ,Nat.pow_succ] at sum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < four x by omega)
  rw [Nat.pow_succ]
  grind

end Ternary.Projection
