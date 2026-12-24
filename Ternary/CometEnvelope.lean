import Init

/-!
# A discrete envelope for two competing peak weights

Take Q = d+8 and P = d+12. After removing the common factor 4^d,
the quantity to maximize is max(H(k),G(k)) Q^k (Q+2)^(d-k).
For the H branch in d ≥ 16, comparison of neighbours puts a maximum in the five
central offsets −3 ≤ 2k−d ≤ 1. Pair opposite factors there and keep
the linear correction in Bernoulli's inequality. This gives the
denominator d+441/31. On the G branch only the right half of the interval
matters. There the weighted profile grows to the right endpoint, where
the cubic binomial truncation suffices.
-/
namespace Ternary
namespace CometEnvelope

private def H (d k : Nat) :=
  321408*(d+1)*(d+8)+(d+12)*(93*(d+1)+186*k+131)^2

private def profile (d k : Nat) :=
  H d k * (d+8)^k * (d+10)^(d-k)

private def cap (d : Nat) := 1116*(d+1)*(d+8)*(31*d+441)

private theorem left_step {d k : Nat} (hd : 16 ≤ d) (h : 2*k+4 ≤ d) :
    H d k * (d+10) ≤ H d (k+1) * (d+8) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  have hx : m*(d+12)*(331824+17298*m) ≤ m*(d+12)*(34596*d) :=
    Nat.mul_le_mul_left _ (by omega)
  have hy : 7632384 ≤ 1725424*d+372*d*d := by omega
  have he : H d k * (d+10) + (1725424*d+372*d*d) + m*(d+12)*(34596*d) =
      H d (k+1) * (d+8) + 7632384 + m*(d+12)*(331824+17298*m) := by
    rw [hm]
    unfold H
    grind
  omega

private theorem right_step {d k : Nat} (hd : 16 ≤ d) (h : d ≤ 2*k) :
    H d (k+1) * (d+8) ≤ H d k * (d+10) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  have h₀ : H d k = 321408*(d+1)*(d+8)+(d+12)*(186*d+93*m+224)^2 := by
    unfold H
    rw [show 93*(d+1)+186*k+131=186*d+93*m+224 by omega]
  have h₁ : H d (k+1) = 321408*(d+1)*(d+8)+(d+12)*(186*d+93*m+410)^2 := by
    unfold H
    rw [show 93*(d+1)+186*(k+1)+131=186*d+93*m+410 by omega]
  rw [h₀, h₁, hr]
  grind

private theorem rise {d k : Nat} (hd : 16 ≤ d) (h : 2*k+4 ≤ d) :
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

private theorem central {d k : Nat} (hk : k ≤ d) (h₁ : d ≤ 2*k+3) (h₂ : 2*k ≤ d+1) :
    profile d k ≤ cap d * (d+9)^d := by
  have : d = 2*k+3 ∨ d = 2*k+2 ∨ d = 2*k+1 ∨ d = 2*k ∨ 2*k = d+1 := by omega
  rcases this with h|h|h|h|h
  · apply central_aux (r := k) (i := 0) (j := 3) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · apply central_aux (r := k) (i := 0) (j := 2) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · apply central_aux (r := k) (i := 0) (j := 1) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · apply central_aux (r := k) (i := 0) (j := 0) hk rfl (by omega)
    rw [h]; unfold H cap; grind
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    apply central_aux (r := r) (i := 1) (j := 0) hk (by omega) (by omega)
    rw [show d=2*r+1 by omega, hr]; unfold H cap; grind

private theorem up_to {d k j : Nat} (hd : 16 ≤ d) (h : k ≤ j) (hj : 2*j+2 ≤ d) :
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
  · by_cases h₁ : d ≤ 2*k+3
    · by_cases h₂ : 2*k ≤ d+1
      · exact central hk h₁ h₂
      · have h := down_to (j := (d+1)/2) hd (by omega) hk (by omega)
        exact Nat.le_trans h (central (by omega) (by omega) (by omega))
    · have h := up_to (d := d) (k := k) (j := (d-2)/2) hd (by omega) (by omega)
      exact Nat.le_trans h (central (by omega) (by omega) (by omega))
  · exact small ⟨d, by omega⟩ ⟨k, by omega⟩ hk

private def G (d k : Nat) :=
  321408*(d+1)*(d+8)+(d+12)*(87552*k^2)

private def second (d k : Nat) :=
  G d k * (d+8)^k * (d+10)^(d-k)

/-- Only the upper half of the second branch can improve on H. -/
private theorem initial {d k : Nat} (h : 2*k ≤ d) : G d k ≤ H d k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold G H
  grind

private theorem rising_step {d k : Nat} (hk : k ≤ d) (h : d ≤ 2*k) :
    G d k * (d+10) ≤ G d (k+1) * (d+8) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show u ≤ k by omega)
  rw [hu, hv]
  unfold G
  grind

private theorem second_edge {d k : Nat} (hk : k ≤ d) (h : d ≤ 2*k) :
    second d k ≤ second d d := by
  suffices ∀ j, k ≤ j → j ≤ d → second d k ≤ second d j from this d hk (Nat.le_refl _)
  intro j hj
  induction hj with
  | refl => exact fun _ => Nat.le_refl _
  | @step i hi ih =>
    have hki : k ≤ i := hi
    intro hm
    apply Nat.le_trans (ih (by omega))
    unfold second
    rw [show d-i = d-(i+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = G d i * (d+10) * ((d+8)^i * (d+10)^(d-(i+1))) := by ac_rfl
      _ ≤ G d (i+1) * (d+8) * ((d+8)^i * (d+10)^(d-(i+1))) :=
        Nat.mul_le_mul_right _ (rising_step (by omega) (by omega))
      _ = _ := by ac_rfl

/-- Six times the cubic binomial truncation, scaled to an integral
polynomial. Writing d = t+2 removes all subtractions. -/
private def cubic (q t : Nat) :=
  6*q^3 + 6*(t+2)*q^2 + 3*(t+2)*(t+1)*q + (t+2)*(t+1)*t

private theorem cubic_bound (q t : Nat) :
    cubic q t * q^(t+2) ≤ 6*q^3 * (q+1)^(t+2) := by
  induction t with
  | zero => unfold cubic; grind
  | succ t ih =>
    rw [show t.succ+2 = (t+2)+1 by omega, Nat.pow_succ q (t+2), Nat.pow_succ (q+1) (t+2)]
    calc
      _ = cubic q (t+1) * q * q^(t+2) := by ac_rfl
      _ ≤ cubic q t * (q+1) * q^(t+2) := Nat.mul_le_mul_right _ (by unfold cubic; grind)
      _ = cubic q t * q^(t+2) * (q+1) := by ac_rfl
      _ ≤ 6*q^3 * (q+1)^(t+2) * (q+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

private theorem endpoint (d : Nat) : second d d ≤ cap d * (d+9)^d := by
  match d with
  | 0 | 1 => decide +kernel
  | t+2 =>
    let q := t+2+8
    have hz : 0 < 6*q^3 := by unfold q; grind
    have hc : 6*q^3 * G (t+2) (t+2) ≤ cap (t+2) * cubic q t := by
      unfold q G cap cubic
      grind
    apply Nat.le_of_mul_le_mul_left _ hz
    simp only [second, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    calc
      _ = 6*q^3 * G (t+2) (t+2) * q^(t+2) := by unfold q; ac_rfl
      _ ≤ cap (t+2) * cubic q t * q^(t+2) := Nat.mul_le_mul_right _ hc
      _ = cap (t+2) * (cubic q t * q^(t+2)) := by ac_rfl
      _ ≤ cap (t+2) * (6*q^3 * (q+1)^(t+2)) := Nat.mul_le_mul_left _ (cubic_bound q t)
      _ = _ := by rw [show q+1 = t+2+9 by rfl]; ac_rfl

private theorem both {d k : Nat} (hk : k ≤ d) :
    (321408*(d+1)*(d+8)+(d+12)*max ((93*(d+1)+186*k+131)^2) (87552*k^2)) *
      (d+8)^k * (d+10)^(d-k) ≤ cap d * (d+9)^d := by
  rcases Nat.le_total ((93*(d+1)+186*k+131)^2) (87552*k^2) with h|h
  · rw [Nat.max_eq_right h]
    rcases Nat.le_total d (2*k) with hl|hl
    · exact Nat.le_trans (second_edge hk hl) (endpoint d)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (initial hl)))
        (profile_bound hk)
  · rw [Nat.max_eq_left h]
    exact profile_bound hk

theorem weight_bound {d k : Nat} (hk : k ≤ d) :
    8 * 2^d * (321408*(d+1)*(d+8)+(d+12)*max ((93*(d+1)+186*k+131)^2) (87552*k^2)) * ((2*(d+8))^k * ((d+12)+(d+8))^(d-k)) ≤
      8928*(d+1)*(d+8)*(31*d+441)*((d+12)+3*(d+8))^d := by
  have h := Nat.mul_le_mul_left (2^d*2^d) (both hk)
  have hx : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [show (d+12)+(d+8)=2*(d+10) by omega,
      show (d+12)+3*(d+8)=2*2*(d+9) by omega,
      Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  unfold cap at h
  calc
    _ = 8 * ((2^d*(2^k*2^(d-k))) *
        ((321408*(d+1)*(d+8)+(d+12)*max ((93*(d+1)+186*k+131)^2) (87552*k^2)) * (d+8)^k * (d+10)^(d-k))) := by ac_rfl
    _ ≤ 8 * ((2^d*2^d) * (1116*(d+1)*(d+8)*(31*d+441) * (d+9)^d)) := by rw [hx]; exact Nat.mul_le_mul_left _ h
    _ = _ := by rw [show 8928 = 8*1116 by rfl]; ac_rfl

end CometEnvelope
end Ternary
