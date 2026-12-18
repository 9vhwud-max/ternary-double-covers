import Ternary.Lower

/-!
# An explicit dimension-only bound

Set the weight of a full axis to d + 9 and that of each singleton to d + 5.
The largest contribution comes from a box with k pair sides satisfying
d ≤ 2k ≤ d + 2. This puts enough of the smaller factors in its weight
to apply the elementary estimate (d+5)(d+7) ≤ (d+6)².
-/

namespace Ternary
namespace Lower

/-- Remove a common factor 2^d/(d+5) from each box's contribution. -/
private def scaled (d k : Nat) : Nat :=
  (3*(d+5) + k*(d+9)) * (d+5)^k * (d+7)^(d-k)

private theorem scaled_eq {d k : Nat} (hk : k ≤ d) :
    (d+5) * weight (d+9) (d+5) d k = 2^d * scaled d k := by
  have hp : (d+5) * (2*k*(d+9)*(2*(d+5))^(k-1)) =
      k*(d+9)*(2*(d+5))^k := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ]; grind
  have hx : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  unfold weight scaled
  rw [← Nat.mul_assoc, Nat.mul_add, hp,
    show d+9+(d+5) = 2*(d+7) by omega,
    Nat.mul_pow, Nat.mul_pow, ← hx]
  grind

/-- Compare adjacent entries of the weight sequence after removing
    the positive common factor (d+5)^k (d+7)^(d-k-1). -/
private theorem step_eq {d k : Nat} (hk : k < d) :
    scaled d (k+1) + ((2*k+1)*(d+9)) * ((d+5)^k * (d+7)^(d-(k+1))) =
    scaled d k + (d*(d+9)+24) * ((d+5)^k * (d+7)^(d-(k+1))) := by
  unfold scaled
  rw [show d - k = d - (k+1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
  grind

private theorem rising {d k : Nat} (h : 2*k < d) : scaled d k ≤ scaled d (k+1) := by
  have hv := step_eq (k := k) (d := d) (by omega)
  have hc : (2*k+1)*(d+9) ≤ d*(d+9)+24 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h) (by omega)
  have := Nat.mul_le_mul_right ((d+5)^k * (d+7)^(d-(k+1))) hc
  omega

private theorem falling {d k : Nat} (hk : k < d) (h : d+1 ≤ 2*k) :
    scaled d (k+1) ≤ scaled d k := by
  have hv := step_eq hk
  have hc : d*(d+9)+24 ≤ (2*k+1)*(d+9) := by
    have hd : 3 ≤ d := by omega
    have hp := Nat.mul_le_mul_right (d+9) (show d+2 ≤ 2*k+1 by omega)
    rw [Nat.add_mul d 2] at hp
    omega
  have := Nat.mul_le_mul_right ((d+5)^k * (d+7)^(d-(k+1))) hc
  omega

private theorem paired (d k j : Nat) (hj : j ≤ k) :
    (d+5)^k * (d+7)^j ≤ (d+6)^(k+j) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm j r, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_pow, Nat.add_assoc,
    Nat.pow_add, Nat.pow_add, ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) r) (Nat.pow_le_pow_left (by grind) j)


private theorem middle {d k : Nat} (hk : k ≤ d) (h₁ : d ≤ 2*k) (h₂ : 2*k ≤ d+2) :
    2 * scaled d k ≤ (d+12)*(d+5)*(d+6)^d := by
  have hbase := paired d k (d-k) (by omega)
  rw [Nat.add_sub_of_le hk] at hbase
  have hfront : 2 * (3*(d+5) + k*(d+9)) ≤ (d+12)*(d+5) := by
    have := Nat.mul_le_mul_right (d+9) h₂
    grind
  unfold scaled
  rw [Nat.mul_assoc (3*(d+5) + k*(d+9)), ← Nat.mul_assoc]
  exact Nat.mul_le_mul hfront hbase

private theorem up_to {d k j : Nat} (h : k ≤ j) (hj : 2*j ≤ d+1) :
    scaled d k ≤ scaled d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans (ih (by omega)) (rising (by omega))

private theorem down_to {d k j : Nat} (h : j ≤ k) (hk : k ≤ d) (hj : d+1 ≤ 2*j) :
    scaled d k ≤ scaled d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih =>
    have hm : j ≤ m := h
    exact Nat.le_trans (falling (by omega) (by omega)) (ih (by omega))

private theorem scaled_bound {d k : Nat} (hk : k ≤ d) :
    2 * scaled d k ≤ (d+12)*(d+5)*(d+6)^d := by
  by_cases h₁ : d ≤ 2*k
  · by_cases h₂ : 2*k ≤ d+2
    · exact middle hk h₁ h₂
    · have h := down_to (j := (d+2)/2) (by omega) hk (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) (middle (by omega) (by omega) (by omega))
  · have h := up_to (d := d) (k := k) (j := (d+1)/2) (by omega) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (middle (by omega) (by omega) (by omega))

private theorem explicit_weight {d k : Nat} (hk : k ≤ d) :
    2 * 2^d * weight (d+9) (d+5) d k ≤ (d+12)*(d+9+3*(d+5))^d := by
  apply Nat.le_of_mul_le_mul_left (c := d+5) _ (by omega)
  have hp : (d+9+3*(d+5))^d = 2^d * 2^d * (d+6)^d := by
    rw [show d+9+3*(d+5) = 2*2*(d+6) by omega, Nat.mul_pow, Nat.mul_pow]
  rw [hp, Nat.mul_left_comm, scaled_eq hk]
  have h := Nat.mul_le_mul_left (2^d * 2^d) (scaled_bound hk)
  grind

private theorem explicit_total {d : Nat} (L : List (Box d)) :
    2 * 2^d * (L.map fun b => weight (d+9) (d+5) d (pairs b)).sum ≤
    (d+12)*L.length*(d+9+3*(d+5))^d := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := explicit_weight (pairs_le b)
    grind

end Lower

/-- Explicit lower bound from the weighted window inequality. -/
theorem explicit_lower_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    12 * 2^d ≤ (d+12) * L.length := by
  have h₁ := Nat.mul_le_mul_left (2 * 2^d) (Lower.weighted (d+9) (d+5) h)
  have h₂ := Nat.le_trans h₁ (Lower.explicit_total L)
  rw [← Nat.mul_assoc, show 2 * 2^d * 6 = 12 * 2^d by grind] at h₂
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (by omega))

end Ternary
