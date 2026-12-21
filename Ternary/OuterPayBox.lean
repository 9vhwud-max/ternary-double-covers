import Ternary.OuterPayWeak

/-! Actual box occurrences meeting the weak closure. -/
namespace Ternary.Active.Refine.Foot.Offset.OuterPay
open Chart Lower Corner Cascade RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

def Touch (L : List (Box d)) (b : Box d) (x : Window d) :=
  weakSet L x ≠ 0 ∧ oddHit x b = 1

def Parallel (L : List (Box d)) (b : Box d) :=
  ∀ j, ∃ x u v, u ≠ v ∧ Touch L b (put x j u) ∧ Touch L b (put x j v)

noncomputable def slots (L : List (Box d)) (b : Box d) :=
  if ∃ x, Touch L b x then if Parallel L b then 2 else 1 else 0

private theorem half (L : List (Box d)) (b : Box d) (n : ¬ Parallel L b) :
    2*subtotal (weakSet L) (fun x => oddHit x b) ≤ 2^d := by
  obtain ⟨j,h⟩ : ∃ j, ∀ x u v, u ≠ v → Touch L b (put x j u) → ¬ Touch L b (put x j v) := by
    apply Classical.byContradiction; intro no; apply n; intro j
    apply Classical.byContradiction; intro bad
    exact no ⟨j,fun x u v q a e => bad ⟨x,u,v,q,a,e⟩⟩
  let f := fun x => weakSet L x * oddHit x b
  have p (x) : f x ≤ oddHit x b := by
    unfold f; exact Nat.le_trans (Nat.mul_le_mul_right _
      (show weakSet L x ≤ 1 by unfold weakSet Cascade.outside;omega)) (Nat.le_of_eq (Nat.one_mul _))
  have t (x) (u : f x ≠ 0) : Touch L b x := by
    have ph := p x; unfold f at u ph
    refine ⟨fun z => u (by rw [z,Nat.zero_mul]),?_⟩
    unfold oddHit at *; omega
  have r (x) : 2*allAt j f x ≤ allAt j (fun y => oddHit y b) x := by
    have q (u v) (e : u ≠ v) : f (put x j u) = 0 ∨ f (put x j v) = 0 := by
      by_cases z : f (put x j u) = 0
      · exact Or.inl z
      exact Or.inr (Classical.byContradiction fun m => h x u v e (t _ z) (t _ m))
    have := q none (some 0) (by decide); have := q none (some 1) (by decide)
    have := q none (some 2) (by decide); have := q (some 0) (some 1) (by decide)
    have := q (some 0) (some 2) (by decide); have := q (some 1) (some 2) (by decide)
    have a (v) : f (put x j v) ≤ 1 := by have := p (put x j v); unfold oddHit at *; omega
    have := a none;have := a (some 0);have := a (some 1);have := a (some 2)
    have z := Corner.odd_parity x b j
    have l : allAt j f x ≤ allAt j (fun y => oddHit y b) x := by
      have := p (put x j none);have := p (put x j (some 0))
      have := p (put x j (some 1));have := p (put x j (some 2))
      simp only [allAt,sum4,sum3]; omega
    simp only [allAt,sum4,sum3] at z l ⊢
    omega
  have u := census_mono 1 1 r
  rw [census_mul,average,average,odd_count] at u
  simp only [subtotal]; unfold f at u; omega

theorem capacity (L : List (Box d)) (b : Box d) :
    2*subtotal (weakSet L) (fun x => oddHit x b) ≤ 2^d * slots L b := by
  unfold slots; split
  · split
    · have p (x) : weakSet L x * oddHit x b ≤ oddHit x b :=
        Nat.le_trans (Nat.mul_le_mul_right _
          (show weakSet L x ≤ 1 by unfold weakSet Cascade.outside;omega)) (Nat.le_of_eq (Nat.one_mul _))
      have := census_mono 1 1 p; rw [odd_count] at this;simp only [subtotal];omega
    rename_i n; rw [Nat.mul_one];exact half L b n
  rename_i no
  have z (x) : weakSet L x * oddHit x b = 0 := by
    by_cases t : weakSet L x = 0
    · simp [t]
    have n : oddHit x b ≠ 1 := fun e => no ⟨x,t,e⟩
    rw [show oddHit x b = 0 by unfold oddHit at *;omega,Nat.mul_zero]
  simp only [subtotal,z,census_const,Nat.mul_zero,Nat.zero_mul,Nat.le_refl]

theorem required (h : Double L) (w : Five L) (sm : L.length ≤ 2^d) :
    111*2^d + 9865*(2^d-L.length) < 550*total L (slots L) := by
  have q := total_le L _ _ (fun b _ => capacity L b)
  unfold subtotal at q
  rw [total_scale,total_scale,←census_total 1 1 L (fun x b => weakSet L x * oddHit x b)] at q
  simp only [total_scale] at q
  have t := (scarce h w sm).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 111,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_left_comm (2^d) 9865,Nat.mul_left_comm (2^d) 550]
  unfold subtotal count at t;omega

theorem clearing (h : Double L) (w : Five L)
    (cheap : 33*census 1 1 (weakSet L) ≤ 10*4^d + 142*census 1 1 (free L) +
      80*subtotal (safe L) (surplusMark L) ∨ 550*total L (slots L) ≤ 111*2^d) :
    2^d < L.length := by
  apply Nat.lt_of_not_ge; intro sm
  have := (scarce h w sm).1
  have := required h w sm
  omega

theorem nine {L : List (Box 9)} (h : Double L) (w : Five L) (sm : L.length < 512) :
    83394 ≤ census 1 1 (weakSet L) ∧ 31045 ≤ subtotal (weakSet L) (count L) ∧
      122 ≤ total L (slots L) := by
  have e : L.length ≤ 2^9 := by omega
  have := scarce h w e
  have := required h w e
  omega

end Ternary.Active.Refine.Foot.Offset.OuterPay
