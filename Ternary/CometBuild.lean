import Ternary.CometBuildUpper

/-! A converse for schedules of positive widths, not for arbitrary covers. -/
namespace Ternary.CometBuild
open Cycle
set_option maxHeartbeats 3000000

private theorem double_le_pow (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    by_cases h : n = 0
    · subst n;decide
    omega

private theorem dropBound {k j : Nat} :
    2*j*((k+1)*2^k) ≤ 2*k*((k+1)*2^k) + j*2^j := by
  by_cases h : j ≤ k
  · have := Nat.mul_le_mul_right ((k+1)*2^k) (Nat.mul_le_mul_left 2 h);omega
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  have u := Nat.mul_le_mul (Nat.mul_le_mul (double_le_pow t)
    (show k+1≤j by omega)) (Nat.le_refl (2^k))
  have w : 2*t*((k+1)*2^k) ≤ j*2^j := by
    rw [e] at u ⊢
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))
  rw [e,Nat.mul_add,Nat.add_mul]
  rw [e] at w
  exact Nat.add_le_add_left w _

private theorem project {N q r j D A c e : Nat}
    (ih : N*D ≤ N*q*e+r*D)
    (g : N*A ≤ N*q + N*c + j*A) (p : c ≤ A) :
    N*(D*A) ≤ N*q*(D+c*e)+(r+j)*(D*A) := by
  have a := Nat.mul_le_mul_left c ih
  have b := Nat.mul_le_mul_left D g
  have z := Nat.mul_le_mul_left (r*D) p
  grind

/-- A common linear minorant for all width choices. -/
theorem minorant {k d e : Nat} (hk : 0 < k) (s : Schedule d e) :
    (k+1)*2^k*2^d ≤ (k+1)*2^k*(2*k-1)*e+d*2^d := by
  induction s with
  | start r =>
    have h := Nat.mul_le_mul_left ((k+1)*2^k)
      (show 1 ≤ 2*k-1 by omega)
    rw [Nat.mul_one] at h
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  | @step r e j jp _ ih =>
    have c := len_masks j jp
    rw [Nat.pow_add]
    apply project ih _ (by omega)
    have a := congrArg (fun z => z * ((k+1)*2^k)) c
    have b := congrArg (fun z => z * ((k+1)*2^k)) (show 2*k-1+1=2*k by omega)
    have g := dropBound (k:=k) (j:=j)
    grind

theorem barrier {k d e : Nat} (hk : 0 < k) (hd : d ≤ 2^k) (s : Schedule d e) :
    2^d < (2*k+1)*e := by
  have a := minorant hk s
  have b := Nat.mul_le_mul_right (2^d) hd
  have u : k*2^d ≤ (k+1)*(2*k-1)*e := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    grind
  have v : 0 < e := by
    have := Nat.mul_pos hk (Nat.two_pow_pos d)
    by_cases h : e=0
    · rw [h,Nat.mul_zero] at u;omega
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=k)
  have p := congrArg (fun z => (k+1)*z) (show 2*k-1+1=2*k by omega)
  have q := congrArg (fun z => z*e) p
  grind

end Ternary.CometBuild
