import Ternary.FlowGainJoint

/-! A remaining positive shortfall requires a genuine light two-way
competition for the same carriers. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

open SupportCode
variable {M : Fin d → Window d → Nat}

theorem local_price (cov : Double L) (five : size A = 5)
    (p : Pick L A M (occupied L)) (nz : count L x ≠ 0) :
    let t := Foot.degree M
    let R := total L (charge A x)
    let F := income L A (Outer L A (occupied L)) (Keep L A (occupied L)) t x +
      plus L A t x - minus L A t x
    32*w (h A x) ≤ R ∧ F ≤ R ∧ (count L x ≥ 4 → F + 14*w (h A x) ≤ R) := by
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
  have lo : 2 ≤ count L x := by
    have h : count L x % 4 + 2*carry L x = 2 := carry_formula cov x; omega
  have sc {a b c : Nat} (h : a * count L x ≤ c) (v : b ≤ count L x) :
      b * a ≤ c := Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ v) h
  have m₂ := sc m lo; have u₂ := sc u lo
  change 32 * w (h A x) ≤ total L (charge A x) ∧ F ≤ total L (charge A x) ∧
    (4 ≤ count L x → F + 14*w (h A x) ≤ total L (charge A x))
  refine ⟨by omega,by omega,fun b => ?_⟩
  have m₄ := sc m b; have u₄ := sc u b
  omega

theorem exposed (cov : Double L) (five : size A = 5) (p : Pick L A M (occupied L))
    (due : scar L A C r M x ≠ 0) :
    count L x = 2 ∧ h A x ≤ 3 ∧ Foot.degree M x ≠ 0 ∧
      ∃ j, receipts L A C r j x ≠ 0 ∧ Live L A j x := by
  by_cases z : count L x = 0
  · simp [scar,debit,income,plus,penalty,occupied,z] at due
  obtain ⟨b,ll,g⟩ := local_price cov five p z
  have e : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  have a : active L A x = 1 := by
    apply Classical.byContradiction; intro no
    have := outside_odd (L:=L) (A:=A) x
    have t : penalty L A (occupied L) w x = 0 := by
      simp [penalty,occupied,emptyAt,z,show active L A x = 0 by omega]
    unfold scar debit credit at due; rw [t] at due; omega
  have t : penalty L A (occupied L) w x = 14 * w (h A x) := by
    simp [penalty,occupied,emptyAt,z,a]
  unfold scar debit credit at due; rw [t] at due
  have mass : count L x = 2 := by omega
  have receipt : ∃ j, receipts L A C r j x ≠ 0 ∧ Live L A j x := by
    apply Classical.byContradiction; intro no
    have nil (j) : receipts L A C r j x = 0 := by
      by_cases v : Live L A j x
      · exact Classical.byContradiction fun u => no ⟨j,u,v⟩
      have nf : ¬Free L A C r j x := fun q => v q.1
      simp [receipts,central,Outer.bit,v,edge,nf]
    have high : 7 ≤ pocket L A C r x := by
      simp [pocket,occupied,a,nil,z,sumI_zero]
    have q := Nat.mul_le_mul_left (w (h A x)) high
    rw [Nat.mul_comm _ 7] at q
    omega
  refine ⟨mass,?_,?_,receipt⟩
  · apply Nat.le_of_not_lt; intro n
    have g0 : Cascade.g (h A x) = 0 := by
      obtain ⟨v,r⟩ := Nat.exists_eq_add_of_le (show 4 ≤ h A x by omega)
      rw [r,Nat.add_comm]; rfl
    have w0 : w (h A x + 1) = 0 := by
      obtain ⟨v,r⟩ := Nat.exists_eq_add_of_le (show 4 ≤ h A x by omega)
      rw [r,Nat.add_comm 4]; rfl
    simp [income,plus,occupied,z,Keep,Outer,emptyAt,g0,w0] at due
    omega
  intro n
  simp [income,plus,occupied,z,Keep,Outer,emptyAt,n] at due
  omega

theorem outgoing (cov : Double L) (five : size A = 5) (p : Pick L A M (occupied L))
    (due : scar L A C r M x ≠ 0) :
    ∃ i j, ¬A i ∧ A j ∧ serves L i x ∧ receipts L A C r j x ≠ 0 ∧ Live L A j x ∧
      count L (put x i none) = 0 ∧ Y L A (put x i none) = 1 ∧ changes L i j := by
  obtain ⟨_,_,nz,j,hj,q⟩ := exposed cov five p due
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
  refine ⟨i,j,a,q.1.1,b,hj,q,z,y,x,none,b.1.1,?_⟩
  intro eq
  exact Y_eq.mp y ⟨j,q.1.1,eq.trans q.1.2.1⟩

end Ternary.Active.Refine.Cascade.Flow
