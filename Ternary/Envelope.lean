import Init

/-!
# A discrete envelope for the triangle weights

Take Q = d+8 and P = d+12. After removing the common factor 4^d,
the quantity to maximize is H(k) Q^k (Q+2)^(d-k).
For d ≥ 16, comparison of neighbours puts a maximum in the four
central offsets −2 ≤ 2k−d ≤ 1. Pair opposite factors there and keep
the linear correction in Bernoulli's inequality. This gives the
denominator d+27/2, without exponentials or floating point arithmetic.
-/
namespace Ternary
namespace Envelope

private def H (d k : Nat) :=
  36*(d+1)*(d+8)+(d+12)*(d+2+2*k)^2

private def profile (d k : Nat) :=
  H d k * (d+8)^k * (d+10)^(d-k)

private def cap (d : Nat) := 2*(d+1)*(d+8)*(2*d+27)

private theorem left_step {d k : Nat} (hd : 16 ≤ d) (h : 2*k+3 ≤ d) :
    H d k * (d+10) ≤ H d (k+1) * (d+8) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  have hx : 2*(300+m*(d+12)*(18+m)) ≤ 2*(107*d+m*(d+12)*(2*d)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))
  have he : H d k * (d+10) + 2*(107*d+m*(d+12)*(2*d)) =
      H d (k+1) * (d+8) + 2*(300+m*(d+12)*(18+m)) := by
    rw [hm]
    unfold H
    grind
  omega

private theorem right_step {d k : Nat} (hd : 16 ≤ d) (h : d ≤ 2*k) :
    H d (k+1) * (d+8) ≤ H d k * (d+10) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  unfold H
  rw [Nat.mul_succ 2 k, hm, hr]
  grind

private theorem rise {d k : Nat} (hd : 16 ≤ d) (h : 2*k+3 ≤ d) :
    profile d k ≤ profile d (k+1) := by
  unfold profile
  rw [show d-k = d-(k+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
  calc
    _ = H d k * (d+10) * ((d+8)^k * (d+10)^(d-(k+1))) := by ac_rfl
    _ ≤ H d (k+1) * (d+8) * ((d+8)^k * (d+10)^(d-(k+1))) :=
      Nat.mul_le_mul_right _ (left_step hd h)
    _ = _ := by ac_rfl

private theorem fall {d k : Nat} (hd : 16 ≤ d) (hk : k < d) (h : d ≤ 2*k) :
    profile d (k+1) ≤ profile d k := by
  unfold profile
  rw [show d-k = d-(k+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
  calc
    _ = H d (k+1) * (d+8) * ((d+8)^k * (d+10)^(d-(k+1))) := by ac_rfl
    _ ≤ H d k * (d+10) * ((d+8)^k * (d+10)^(d-(k+1))) :=
      Nat.mul_le_mul_right _ (right_step hd h)
    _ = _ := by ac_rfl

/-- Discard no more than the terms of degree ≥ 2 in (a+1)^r. -/
private theorem bernoulli (a r : Nat) : (a+r)*a^r ≤ a*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((a+(r+1))*a)*a^r := by ac_rfl
      _ ≤ (a+r)*(a+1)*a^r := Nat.mul_le_mul_right _ (by grind)
      _ = (a+r)*a^r*(a+1) := by ac_rfl
      _ ≤ a*(a+1)^r*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- The integer tangent bound for r paired factors. -/
private theorem paired {q r x y : Nat} (hq : 0 < q)
    (h : x * (q*(q+2)) ≤ y * (q*(q+2)+r)) :
    x*(q*(q+2))^r ≤ y*(q+1)^(2*r) := by
  let a := q*(q+2)
  have ha : 0 < a := Nat.mul_pos hq (by omega)
  rw [Nat.pow_mul, show (q+1)^2 = a+1 by unfold a; grind]
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = x*a*a^r := by unfold a; ac_rfl
    _ ≤ y*(a+r)*a^r := Nat.mul_le_mul_right _ h
    _ = y*((a+r)*a^r) := by ac_rfl
    _ ≤ y*(a*(a+1)^r) := Nat.mul_le_mul_left _ (bernoulli a r)
    _ = _ := by ac_rfl

private theorem central_aux {d k r i j : Nat} (hk : k ≤ d) (e : k = r+i) (f : d-k = r+j)
    (h : H d k * (d+8)^i * (d+10)^j * ((d+8)*(d+10)) ≤
        cap d * (d+9)^(i+j) * ((d+8)*(d+10)+r)) :
    profile d k ≤ cap d * (d+9)^d := by
  have hp := paired (q := d+8) (r := r) (by omega) h
  unfold profile
  rw [show (d+8)^k = (d+8)^r*(d+8)^i by rw [e, Nat.pow_add],
      f, Nat.pow_add,
      show (d+9)^d = (d+9)^(2*r)*(d+9)^(i+j) by rw [← Nat.pow_add]; congr 1; omega]
  rw [Nat.mul_pow, show d+8+2=d+10 by rfl, show d+8+1=d+9 by rfl] at hp
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hp (Nat.le_of_eq (by ac_rfl)))

private theorem central {d k : Nat} (hk : k ≤ d) (h₁ : d ≤ 2*k+2) (h₂ : 2*k ≤ d+1) :
    profile d k ≤ cap d * (d+9)^d := by
  have : d = 2*k+2 ∨ d = 2*k+1 ∨ d = 2*k ∨ 2*k = d+1 := by omega
  rcases this with h|h|h|h
  · apply central_aux (r := k) (i := 0) (j := 2) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · apply central_aux (r := k) (i := 0) (j := 1) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · apply central_aux (r := k) (i := 0) (j := 0) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    apply central_aux (r := r) (i := 1) (j := 0) hk (by omega) (by omega)
    rw [show d=2*r+1 by omega, hr]; unfold H cap; grind

private theorem up_to {d k j : Nat} (hd : 16 ≤ d) (h : k ≤ j) (hj : 2*j+1 ≤ d) :
    profile d k ≤ profile d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih (by omega)) (rise hd (by omega))

private theorem down_to {d k j : Nat} (hd : 16 ≤ d) (h : j ≤ k) (hk : k ≤ d) (hj : d ≤ 2*j) :
    profile d k ≤ profile d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih =>
    have hm : j ≤ m := h
    exact Nat.le_trans (fall hd (by omega) (by omega)) (ih (by omega))

private theorem small : ∀ d k : Fin 16, k.val ≤ d.val →
    profile d.val k.val ≤ cap d.val * (d.val+9)^d.val := by decide +kernel

private theorem profile_bound {d k : Nat} (hk : k ≤ d) :
    profile d k ≤ cap d * (d+9)^d := by
  by_cases hd : 16 ≤ d
  · by_cases h₁ : d ≤ 2*k+2
    · by_cases h₂ : 2*k ≤ d+1
      · exact central hk h₁ h₂
      · have h := down_to (j := (d+1)/2) hd (by omega) hk (by omega)
        exact Nat.le_trans h (central (by omega) (by omega) (by omega))
    · have h := up_to (d := d) (k := k) (j := (d-1)/2) hd (by omega) (by omega)
      exact Nat.le_trans h (central (by omega) (by omega) (by omega))
  · exact small ⟨d, by omega⟩ ⟨k, by omega⟩ hk

theorem weight_bound {d k : Nat} (hk : k ≤ d) :
    2^d * (36*(d+1)*(d+8)+(d+12)*(d+2+2*k)^2) * ((2*(d+8))^k * ((d+12)+(d+8))^(d-k)) ≤
      2*(d+1)*(d+8)*(2*d+27)*((d+12)+3*(d+8))^d := by
  have h := Nat.mul_le_mul_left (2^d*2^d) (profile_bound hk)
  have hx : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [show (d+12)+(d+8)=2*(d+10) by omega,
      show (d+12)+3*(d+8)=2*2*(d+9) by omega,
      Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  unfold profile H cap at h
  calc
    _ = (2^d*(2^k*2^(d-k))) *
        ((36*(d+1)*(d+8)+(d+12)*(d+2+2*k)^2) * (d+8)^k * (d+10)^(d-k)) := by ac_rfl
    _ ≤ (2^d*2^d) * (2*(d+1)*(d+8)*(2*d+27) * (d+9)^d) := by rw [hx]; exact h
    _ = _ := by ac_rfl

end Envelope

theorem envelope_strong {d : Nat} (_hd : 1 ≤ d) :
    ∃ P Q : Nat, 0<Q ∧ ∀ k : Nat, k ≤ d →
      2^d * (36*(d+1)*Q + P*(d+2+2*k)^2) * ((2*Q)^k * (P+Q)^(d-k)) ≤
        2*(d+1)*Q*(2*d+27)*(P+3*Q)^d :=
  ⟨d+12, d+8, by omega, fun _ hk => Envelope.weight_bound hk⟩

theorem envelope {d : Nat} (hd : 1 ≤ d) :
    ∃ P Q : Nat, 0<Q ∧ ∀ k : Nat, k ≤ d →
      2^d * (36*(d+1)*Q + P*(d+2+2*k)^2) * ((2*Q)^k * (P+Q)^(d-k)) ≤
        4*(d+1)*Q*(d+14)*(P+3*Q)^d := by
  obtain ⟨P, Q, hQ, h⟩ := envelope_strong hd
  refine ⟨P, Q, hQ, fun k hk => Nat.le_trans (h k hk) ?_⟩
  apply Nat.mul_le_mul_right
  grind

end Ternary
