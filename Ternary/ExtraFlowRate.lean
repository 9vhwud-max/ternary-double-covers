import Ternary.ExtraFlowPrice

/-! Rate one physical pair at most twice. Double billing
requires a third distinct split axis at the same mark. -/
namespace Ternary.Active.Refine.Cascade.Flow.Extra
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}


open SupportCode Foot Foot.Offset
variable {M : Fin d → Window d → Nat}

variable {b c : Box d}

def rate (b c : Box d) := min 2 (Carrier.dist b c - 1)

def Incident (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat) (x : Window d) :=
  Frame L A x ∨ Back L A C r x

noncomputable def unpaid (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (M : Fin d → Window d → Nat) (x : Window d) :=
  scar L A C r M x + 2 * (w (h A x) * toll L A C r x) - spare L A C r M x

theorem rating (cov : Double L) (safe : Safe L A C r) (m : count L x = 2)
    (t : Carrier.atPoint L x = [b,c]) :
    (if Frame L A x then 1 else 0) + (edges L A C r x - 1) ≤ rate b c := by
  have ext (j) : edge L A C r x j ≤ if axis b j = axis c j then 0 else 1 := by
    by_cases v : Free L A C r j x
    · rw [edge,ite_eq_left v,ite_eq_right (differs cov m t v.1)]
      exact Nat.le_refl _
    simp [edge,v]
  have low : edges L A C r x ≤ Carrier.dist b c := sumI_mono ext
  unfold rate
  by_cases y : Frame L A x
  · rw [ite_eq_left y]
    obtain ⟨_,i,j,b',c',a,u,v,z,y,_,q,e,f,_⟩ := y
    have two : edges L A C r x ≤ 2 := by
      rcases safe with o|⟨_,s⟩
      · exact o x
      by_cases three : 3 ≤ edges L A C r x
      · rcases s x three with s|s
        · exact (s i j a u v).elim
        exact (s i a z y).elim
      omega
    rw [t] at q
    obtain ⟨rfl,rfl⟩ := (show b = b' ∧ c = c' by simpa using q)
    have ij : i ≠ j := fun h => a (h.symm ▸ u)
    have row (k) : (if k=i then 1 else 0) + edge L A C r x k ≤
        if axis b k = axis c k then 0 else 1 := by
      by_cases z : k=i
      · subst k
        have no : ¬ Free L A C r i x := fun p => a p.1.1.1
        simp [edge,no,e]
      simpa only [ite_eq_right z,Nat.zero_add] using ext k
    have row' (k) : (if k=i then 1 else 0) + (if k=j then 1 else 0) ≤
        if axis b k = axis c k then 0 else 1 := by
      by_cases z : k=i
      · subst k; simp [e,ij]
      by_cases w : k=j
      · subst k; simp [f,Ne.symm ij]
      simp [z,w]
    have c₁ := sumI_mono row
    have c₂ := sumI_mono row'
    rw [sumI_add,sumI_delta] at c₁
    rw [sumI_add,sumI_delta,sumI_delta] at c₂
    change 1 + edges L A C r x ≤ Carrier.dist b c at c₁
    change 1 + 1 ≤ Carrier.dist b c at c₂
    omega
  rw [ite_eq_right y]
  rcases safe with o|⟨o,_⟩ <;> have := o x <;> omega

theorem billed (cov : Double L) (five : size A = 5) (safe : Safe L A C r)
    (inj : Distinct r) (p : Pick L A M (occupied L)) (due : unpaid L A C r M x ≠ 0) :
    Incident L A C r x ∧ ∃ b c, Carrier.atPoint L x = [b,c] ∧
      unpaid L A C r M x ≤ 4550 * rate b c := by
  unfold unpaid at due
  have m : count L x = 2 := by
    by_cases t : toll L A C r x = 0
    · have q : scar L A C r M x ≠ 0 := by intro g; simp [g,t] at due
      exact (exposed cov five p q).1
    have z : count L x ≠ 0 := by intro e; simp [toll,occupied,e] at t
    have n : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
    have k : ¬ 4 ≤ count L x := fun h =>
      due (Nat.sub_eq_zero_of_le (heavy cov five safe p h))
    omega
  constructor
  · by_cases t : toll L A C r x = 0
    · have q : scar L A C r M x ≠ 0 := by intro g; simp [g,t] at due
      exact Or.inl (Flow.support cov five p q)
    exact Or.inr (crossing cov inj m (overflow safe t).1)
  obtain ⟨b,c,q⟩ := Carrier.two m
  refine ⟨b,c,q,?_⟩
  have f := fee_cap (C:=C) (r:=r) cov five p x
  have g := rating cov safe m q
  have wmax : w (h A x) ≤ 325 := by
    rcases (show h A x = 0 ∨ h A x = 1 ∨ h A x = 2 ∨ h A x = 3 ∨
        h A x = 4 ∨ 5 ≤ h A x by omega) with t|t|t|t|t|t
    · rw [t]; decide
    · rw [t]; decide
    · rw [t]; decide
    · rw [t]; decide
    · rw [t]; decide
    obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le t
    rw [e,Nat.add_comm]; exact Nat.zero_le _
  have bnd : toll L A C r x ≤ 7 * (edges L A C r x - 1) := by
    simp only [toll,occupied,m,show ¬(2:Nat)=0 by decide,ite_false,Nat.one_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have h := Nat.mul_le_mul wmax bnd
  unfold unpaid
  omega

end Ternary.Active.Refine.Cascade.Flow.Extra
