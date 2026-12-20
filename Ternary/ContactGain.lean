import Ternary.UniformToll

namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

noncomputable def edge (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if axis x j = none then 0 else mark L K j (put x j none)

noncomputable def T (L : List (Box d)) (K : Window d → Nat) := sumI (fun j => census 1 1 (mark L K j))
noncomputable def V (L : List (Box d)) (K : Window d → Nat) (x : Window d) := sumI (fun j => edge L K j x)
noncomputable def F (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  K x * occupied L x * crowd L x - V L K x
noncomputable def price (L : List (Box d)) (x : Window d) := if crowd L x = 3 then 4 else 3
noncomputable def W (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  price L x * V L K x

theorem top_edge (s : Island L K a i) (e : edge L K j x ≠ 0) :
    K x = 1 ∧ serves L j x ∧ Top L j (put x j none) ∧ axis x j ≠ none ∧
    count L x = 2 ∧ edge L K j x = 1 := by
  unfold edge at e
  split at e
  · contradiction
  next letter =>
    unfold mark at e
    split at e
    · next p =>
      obtain ⟨n,t⟩ := p
      have g : serves L j x := by simpa only [put_twice,put_back] using keep t.1.1.1 (axis x j)
      rw [s.closed x j g none] at n
      refine ⟨by have := s.binary x; omega,g,t,letter,?_,?_⟩
      · cases eq : axis x j with
        | none => contradiction
        | some u =>
          have z := pos_of_pure t.1 u
          rw [put_twice,←eq,put_back] at z; exact z
      simp [edge,letter,mark,t,s.closed x j g,n]
    contradiction

theorem clip (s : Island L K a i) (x) (j) :
    edge L K j x ≤ K x * occupied L x * vote L x j := by
  by_cases e : edge L K j x=0
  · simp [e]
  obtain ⟨n,g,_,_,z,b⟩ := top_edge s e
  simp [b,n,occupied,z,vote,g]

theorem total (s : Island L K a i) (x) :
    V L K x + F L K x = K x * occupied L x * crowd L x := by
  have e := sumI_mono (clip s x)
  rw [sumI_mul] at e
  exact Nat.add_sub_of_le e

theorem band (w : Five L) (s : Island L K a i) (n : V L K x ≠ 0) :
    K x = 1 ∧ count L x=2 ∧ (crowd L x=3 ∨ crowd L x=4) := by
  obtain ⟨j,m⟩ : ∃ j, edge L K j x ≠ 0 := by
    apply Classical.byContradiction; intro h
    have z (j) : edge L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
    simp [V,z,sumI_zero] at n
  obtain ⟨k,_,p,u,c,_⟩ := top_edge s m
  refine ⟨k,c,?_⟩
  obtain ⟨a,b,c,t,i,j',k⟩ := SoloLine.triple344 w p.1 p.2
  simp only [put_twice] at i j' k
  cases z : axis x j with
  | none => contradiction
  | some v =>
    rcases (show v=a ∨ v=b ∨ v=c by unfold Triple at t; omega) with rfl|rfl|rfl
    · rw [←z,put_back] at i; exact .inl i
    · rw [←z,put_back] at j'; exact .inr j'
    rw [←z,put_back] at k; exact .inr k

theorem budget (w : Five L) (s : Island L K a i) (x) :
    W L K x ≤ 12 ∧ W L K x ≤ 4*V L K x := by
  by_cases z : V L K x = 0
  · simp [W,z]
  obtain ⟨n,p,q⟩ := band w s z
  have e := total s x
  simp [n,p,occupied] at e
  unfold W price; split <;> omega

theorem tally (w : Five L) : census 1 1 (V L K) = 3*T L K ∧ census 1 1 (W L K) = 10*T L K := by
  let J (j) (x) := price L x * edge L K j x
  have row (j : Fin d) (x : Window d) :
      allAt j (edge L K j) x = 3*allAt j (mark L K j) x ∧
      allAt j (J j) x = 10*allAt j (mark L K j) x := by
    have z (u : Fin 3) : mark L K j (put x j (some u)) = 0 := by
      refine ite_eq_right (fun h => ?_)
      have := h.2.1.2.1
      rw [axis_put_self] at this; contradiction
    by_cases p : K (put x j none) ≠ 0 ∧ Top L j (put x j none)
    · obtain ⟨a,b,c,t,h,g,k⟩ := SoloLine.triple344 w p.2.1 p.2.2
      simp only [put_twice] at h g k
      simp only [allAt,reorder t,J,edge,axis_put_self,ite_true,reduceCtorEq,ite_false,put_twice,
        z,show mark L K j (put x j none) = 1 from ite_eq_left p,price,h,g,k]
      simp
    have off : mark L K j (put x j none) = 0 := ite_eq_right p
    simp [allAt,sum4,sum3,J,edge,z,off,axis_put_self,put_twice]
  have a (j : Fin d) :
      census 1 1 (edge L K j) = 3*census 1 1 (mark L K j) ∧
      census 1 1 (J j) = 10*census 1 1 (mark L K j) := by
    have t := congrArg (census 1 1) (funext (fun x => (row j x).1))
    have u := congrArg (census 1 1) (funext (fun x => (row j x).2))
    simp only [census_mul,average] at t u; omega
  have e := congrArg sumI (funext (fun j => (a j).1))
  have f := congrArg sumI (funext (fun j => (a j).2))
  rw [←census_sumI 1 1 (edge L K),sumI_mul] at e
  rw [←census_sumI 1 1 J,sumI_mul] at f
  refine ⟨e,?_⟩
  simp only [J,sumI_mul] at f; exact f

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
