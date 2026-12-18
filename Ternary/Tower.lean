import Ternary.Shadow
import Ternary.TowerBase
import Ternary.Verified
import Ternary.ProjectedBounds

/-!
# A limitation even with arbitrarily many projected inequalities
`Price n g b` represents the claim that the sum of the prices g is at
least b. Take the known finite exceptions as inputs, allow arbitrary
natural layer prices, repeated slicing, nonnegative rational combinations,
and either sign for volume. There is no intermediate integer rounding
rule. The final conversion to an integral number of boxes is permitted.
-/
namespace Ternary.Chart.Relax
open Lower

inductive Price : Nat → (Nat → Nat) → Nat → Prop where
  | small {n} : n ≤ 13 → Price n (fun _ => 1) (floorSize n)
  | four : Price 4 price4 606
  | six : Price 6 price6 167
  | layer {n} (s : Majorant n) : Price n (layerPrice s) (allWeight n (fun t => 60*s.F t) 0)
  | nonlinear {n} (F : Nat → Nat) : Price n (Step.budget n F) (allWeight n (fun t => 50400*F t) 0)
  | slice {n g b} : Price n g b → Price (n+1) (up n g) (3*(n+1)*b)
  | combine {n f g p b c e} (i j a z l : Nat) : Price n f b → Price n g c → 0 < l →
      (∀ k, k ≤ n → i*f k+j*g k+a*2^k ≤ l*p k+z*2^k) →
      l*e+z*(2*3^n) ≤ i*b+j*c+a*(2*3^n) → Price n p e

variable {n d D : Nat} {h : Nat → Nat → Nat} {g : Nat → Nat} {b U B : Nat}

private theorem price_arith {i j a z l e V u v w r s : Nat}
    (hl : 0 < l) (hm : l*e+z*V ≤ i*r+j*s+a*V)
    (hu : D*r ≤ u) (hv : D*s ≤ v)
    (he : i*u+j*v+a*(D*V) ≤ l*w+z*(D*V)) : D*e ≤ w := by
  have := Nat.mul_le_mul_left D hm
  have := Nat.mul_le_mul_left i hu
  have := Nat.mul_le_mul_left j hv
  apply Nat.le_of_mul_le_mul_left _ hl
  grind

private theorem step_floor (k : Nat) : 5600*k ≤ Step.score k := by
  by_cases h : k ≤ 8
  · exact (show ∀ j : Fin 9, 5600*j.val ≤ Step.score j.val by decide +kernel) ⟨k,by omega⟩
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
    rw [Nat.add_comm 9]
    change 5600*(u+9) ≤ 15120*(u+9)
    omega

/-- Any coherent profile satisfying the generating rows tests the full closure. -/
theorem Price.extend (h0 : h 0 0 = 2*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (small : ∀ n, n ≤ d → n ≤ 13 → 2^n*D*floorSize n ≤ mass n h)
    (four : 4 ≤ d → 2^4*D*606 ≤ evalPrice h 4 price4)
    (six : 6 ≤ d → 2^6*D*167 ≤ evalPrice h 6 price6)
    (layer : ∀ n, n ≤ d → ∀ s : Majorant n,
      2^n*D*allWeight n (fun t => 60*s.F t) 0 ≤ evalPrice h n (layerPrice s))
    (nonlin : ∀ n, n ≤ d → ∀ F : Nat → Nat,
      2^n*D*allWeight n (fun t => 50400*F t) 0 ≤ evalPrice h n (Step.budget n F))
    (p : Price n g b) (hn : n ≤ d) :
    2^n*D*b ≤ evalPrice h n g := by
  induction p with
  | small hu => rw [const_eval,Nat.one_mul]; exact small _ hn hu
  | four => exact four hn
  | six => exact six hn
  | layer s => exact layer _ hn s
  | nonlinear F => exact nonlin _ hn F
  | @slice n g b _ ih =>
    rw [projected adj hn, Nat.pow_succ]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul_left _ (ih (by omega)))
  | @combine n f g p b c e i j a z l _ _ hl hc hm ih ik =>
    apply price_arith hl hm (ih hn) (ik hn)
    have he : evalPrice h n (fun k => i*f k+j*g k+a*2^k) ≤
        evalPrice h n (fun k => l*p k+0*p k+z*2^k) := by
      apply monotone
      intro k r ee
      apply Nat.mul_le_mul_left
      simpa using hc k (by omega)
    rw [eval_combine,eval_combine,vol_eval h0 adj hn,Nat.zero_mul,Nat.add_zero] at he
    exact he

theorem Price.test (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (p : Price n g b) (hn : n ≤ d) :
    2^n*D*b ≤ evalPrice h n g := by
  have h0 : h 0 0 = 2*D := by have := base 0 (by omega); omega
  refine Price.extend h0 adj (fun _ => low_mass base adj) (four_price base adj)
    (six_price base adj) (fun _ hn => eval_layer base adj hn) ?_ p hn
  intro n hn F
  have he := eval_floor base adj hn (fun t => 840*F t)
    (fun k t => 25200*F t + F (t+1)*Step.score k) (by
      intro k t _ _
      have := Nat.mul_le_mul_left (F (t+1)) (step_floor k)
      grind)
  simp only [← Nat.mul_assoc, Nat.reduceMul] at he
  exact he

private theorem small_real (hn : n ≤ 13) (L : List (Box n)) (hL : Double L) :
    floorSize n ≤ L.length := by
  have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨
      n=11 ∨ n=12 ∨ n=13 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e := Chart.volume hL
    change total L (fun _ => 1) = 2 at e
    rw [total_const,Nat.one_mul] at e
    exact Nat.le_of_eq e.symm
  · exact cert1.sound hL
  · exact cert2.sound hL
  · exact cert3.sound hL
  · exact four hL
  · exact five_exact.2 L hL
  · exact six_verified hL
  · exact seven_verified hL
  · exact eight_verified hL
  · exact step_nine hL
  · exact step_ten hL
  · exact projected_eleven hL
  · exact projected_twelve hL
  · exact projected_thirteen hL

theorem Price.sound (p : Price n g b) (L : List (Box n)) (hL : Double L) :
    b ≤ total L (fun x => g (pairs x)) := by
  induction p with
  | small hu => rw [total_const, Nat.one_mul]; exact small_real hu L hL
  | four => exact four_cut L hL
  | six => exact integral_price6 L hL
  | nonlinear F => exact Step.layer F hL
  | layer s =>
    have hb := Nat.le_trans (layer_charge hL s.F) (s.bound_all hL)
    rw [layer_total (fun t => 60*s.F t), layer_units] at hb
    exact hb
  | slice _ ih => exact lift_cost _ _ ih L hL
  | @combine n f g p b c e i j a z l _ _ hl hc hm ih ik =>
    have he := total_le L (fun x => i*f (pairs x)+j*g (pairs x)+a*2^pairs x)
      (fun x => l*p (pairs x)+z*2^pairs x) (fun x _ => hc _ (pairs_le x))
    simp only [total_plus,total_scale,Chart.volume hL] at he
    simpa only [Nat.one_mul] using price_arith (D := 1) hl hm
      (by rw [Nat.one_mul]; exact ih L hL) (by rw [Nat.one_mul]; exact ik L hL)
      (by simp only [Nat.one_mul]; exact he)

theorem tower_ceiling (p : Price d (fun _ => U) B)
    (strict : (b-1)*U < B) : (d+1)*(b-1) < 18*2^d := by
  obtain ⟨D,h,hp,base,adj⟩ := beta_exists d
  have he := p.test base adj (Nat.le_refl _)
  rw [const_eval] at he
  have hs := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left strict
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n := d)) hp)) he
  have hi := Nat.mul_le_mul_left U (mass_le base adj)
  rw [show 4^d=2^d*2^d by rw [← Nat.mul_pow]] at hi
  have := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (Nat.succ_pos d)) (show
      (d+1)*(U*mass d h) ≤ U*(18*D*(2^d*2^d)) by rw [Nat.mul_left_comm]; exact hi)
  apply Nat.lt_of_mul_lt_mul_left (a := U*D*2^d)
  grind

/-- In every dimension from eleven onwards this relaxation still has a
fractional model of size at most 2^d−1. This says nothing against the
conjecture for actual double covers. -/
theorem tower_gap (hd : 11 ≤ d) (p : Price d (fun _ => U) B) :
    B ≤ (2^d-1)*U := by
  obtain ⟨D,h,hp,base,adj⟩ := beta_exists d
  have he := p.test base adj (Nat.le_refl _)
  rw [const_eval] at he
  have hh := Nat.le_trans he (Nat.mul_le_mul_left U (gap base adj hp hd))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n := d)) hp)
  exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))

end Ternary.Chart.Relax
