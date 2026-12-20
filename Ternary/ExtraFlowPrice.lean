import Ternary.ExtraFlow

/-! Pointwise cancellation, keeping the entire reserve on heavy
windows until after peripheral collisions are charged. -/
namespace Ternary.Active.Refine.Cascade.Flow.Extra
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}


open SupportCode Foot Foot.Offset
variable {M : Fin d → Window d → Nat}

private theorem heavy_price (cov : Double L) (five : size A = 5)
    (p : Pick L A M (occupied L)) (many : 4 ≤ count L x) :
    let t := Foot.degree M
    let R := total L (charge A x)
    let F := income L A (Outer L A (occupied L)) (Keep L A (occupied L)) t x +
      plus L A t x - minus L A t x
    64*w (h A x) ≤ R ∧ 2 * F ≤ R := by
  have nz : count L x ≠ 0 := by omega
  let t := Foot.degree M
  let F := income L A (Outer L A (occupied L)) (Keep L A (occupied L)) t x +
    plus L A t x - minus L A t x
  have both (b : Box d) (a : b ∈ L) :
      16*w (h A x) * oddHit x b ≤ charge A x b ∧ F * oddHit x b ≤ 2 * charge A x b := by
    have hh : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
    rcases hh with z|z
    · simp [charge,z]
    have l := layers (A:=A) a z
    have kx : t x + k A b ≤ 5 := bound_size cov five p a z
    have q := Cascade.tariff ⟨k A b,by omega⟩ ⟨h A x,by omega⟩ ⟨t x,by omega⟩ l kx
    dsimp only at q
    simp [F,income,plus,minus,charge,z,occupied,nz,Outer,Keep,emptyAt,Nat.mul_assoc] at *
    omega
  have m := total_le L _ _ (fun b a => (both b a).1)
  have u := total_le L _ _ (fun b a => (both b a).2)
  rw [total_scale] at m
  rw [total_scale,total_scale] at u
  have sc {a b c : Nat} (h : a * count L x ≤ c) (v : b ≤ count L x) :
      b * a ≤ c := Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ v) h
  have m₄ := sc m many; have u₄ := sc u many
  change 64 * w (h A x) ≤ total L (charge A x) ∧ 2 * F ≤ total L (charge A x)
  omega

private theorem inner_zero (p : Pick L A M (occupied L)) (quiet : Quiet L A x)
    (q : Live L A j x) : Foot.degree M x = 0 := by
  apply Classical.byContradiction; intro nz
  have e : ∃ i, allAt i (M i) x ≠ 0 := by
    apply Classical.byContradiction; intro no
    have nil (i) : allAt i (M i) x = 0 := Classical.byContradiction fun a => no ⟨i,a⟩
    simp [Foot.degree,nil,sumI_zero] at nz
  obtain ⟨i,t⟩ := e
  have b := (p.run.line i x t).1
  have src : ∃ v, M i (put x i v) ≠ 0 := by
    apply Classical.byContradiction; intro no
    have nil (v) : M i (put x i v) = 0 := Classical.byContradiction fun a => no ⟨v,a⟩
    simp [allAt,sum4,sum3,nil] at t
  obtain ⟨v,u⟩ := src
  obtain ⟨a,s⟩ := p.star i _ u
  rw [axis_put_self] at s
  subst v
  have z := marked p u
  have y : Y L A (put x i none) = 1 := by
    have h := (p.run.stays i _ u).2 none
    rw [put_twice] at h
    simpa [Keep,occupied,z] using h
  rcases quiet with s|s
  · apply s i j a q.1.1
    refine ⟨x,none,b.1.1,?_⟩
    intro eq
    exact Y_eq.mp y ⟨j,q.1.1,eq.trans q.1.2.1⟩
  exact s i a z y

theorem fee_cap (cov : Double L) (five : size A = 5) (p : Pick L A M (occupied L))
    (x : Window d) : scar L A C r M x ≤ 4550 * (if Frame L A x then 1 else 0) := by
  by_cases q : scar L A C r M x = 0
  · simp [q]
  rw [ite_eq_left (support cov five p q),Nat.mul_one]
  obtain ⟨mass,g,_⟩ := exposed cov five p q
  have a : active L A x = 1 := by
    obtain ⟨_,_,_,_,_,_,v,_⟩ := outgoing cov five p q
    exact here v
  have l := (local_price cov five p (show count L x ≠ 0 by omega)).2.1
  have t : penalty L A (occupied L) w x = 14 * w (h A x) := by
    simp [penalty,occupied,emptyAt,mass,a]
  have m : w (h A x) ≤ 325 := by
    rcases (show h A x = 0 ∨ h A x = 1 ∨ h A x = 2 ∨ h A x = 3 by omega)
      with u|u|u|u <;> rw [u] <;> decide
  unfold scar debit credit
  rw [t]
  omega


theorem overflow (safe : Safe L A C r) (nz : toll L A C r x ≠ 0) :
    2 ≤ edges L A C r x ∧ (toll L A C r x ≤ 7 ∨
      (Quiet L A x ∧ toll L A C r x ≤ 14)) ∧ ∃ j, Live L A j x := by
  have z : count L x ≠ 0 := by intro v; simp [toll,occupied,v] at nz
  have t : 2 ≤ edges L A C r x := by
    apply Nat.le_of_not_lt; intro h
    simp [toll,show edges L A C r x - 1 = 0 by omega] at nz
  obtain ⟨j,p⟩ := exists_free (show edges L A C r x ≠ 0 by omega)
  refine ⟨t,?_,j,p.1⟩
  have b : toll L A C r x ≤ 7 * (edges L A C r x - 1) := by
    simp only [toll,occupied,ite_eq_right z,Nat.one_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  rcases safe with h|⟨h,s⟩
  · left; have := h x; omega
  by_cases three : 3 ≤ edges L A C r x
  · right; have := h x; exact ⟨s x three,by omega⟩
  left; omega

theorem heavy (cov : Double L) (five : size A = 5) (safe : Safe L A C r)
    (p : Pick L A M (occupied L)) (many : 4 ≤ count L x) :
    scar L A C r M x + 2 * (w (h A x) * toll L A C r x) ≤ spare L A C r M x := by
  by_cases z : toll L A C r x = 0
  · have t : scar L A C r M x = 0 := by
      apply Classical.byContradiction; intro q
      have := (exposed cov five p q).1; omega
    simp [t,z]
  obtain ⟨_,lim,j,q⟩ := overflow safe z
  have nz : count L x ≠ 0 := by omega
  obtain ⟨m,u⟩ := heavy_price cov five p many
  have pen : penalty L A (occupied L) w x = 14 * w (h A x) := by
    simp [penalty,occupied,emptyAt,nz,here q]
  unfold scar spare debit credit
  rw [pen]
  rcases lim with t|⟨s,t⟩
  · have b := Nat.mul_le_mul_left (w (h A x)) t
    rw [Nat.mul_comm _ 7] at b
    omega
  have b := Nat.mul_le_mul_left (w (h A x)) t
  rw [Nat.mul_comm _ 14] at b
  have zero := inner_zero p s q
  simp [income,plus,occupied,nz,Keep,Outer,emptyAt,zero]
  omega

end Ternary.Active.Refine.Cascade.Flow.Extra
