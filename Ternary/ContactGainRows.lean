import Ternary.ContactGainStar
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

noncomputable def Q (L : List (Box d)) (K : Window d → Nat) (i j : Fin d) (x : Window d) :=
  if V L K x ≤ 2 then 4*V L K x * (component L i j - edge L K j x) else 0

theorem rel (s : Island L K a i) (x) (j) : edge L K j x ≤ component L i j := by
  by_cases e : edge L K j x=0
  · simp [e]
  rw [(relation s e).2.1,(top_edge s e).2.2.2.2.2]; decide

theorem qsum (w : Five L) (s : Island L K a i) (x) : sumI (fun j => Q L K i j x) ≤ 24*F L K x := by
  by_cases z : V L K x = 0
  · simp [Q,z,sumI_zero]
  by_cases b : V L K x ≤ 2
  · let J j := component L i j - edge L K j x
    have e (j) : J j + edge L K j x = component L i j := Nat.sub_add_cancel (rel s x j)
    have t := congrArg sumI (funext e)
    rw [sumI_add] at t
    change sumI J + V L K x = _ at t
    simp only [Q,b,ite_true,sumI_mul]
    change 4*V L K x * sumI J ≤ _
    have v := total s x
    obtain ⟨n,c,y⟩ := band w s z
    simp [n,occupied,c] at v
    have := w i
    rcases (by omega : V L K x = 1 ∨ V L K x = 2) with p|p <;> rw [p] <;> omega
  simp [Q,b,sumI_zero]

theorem at_base (w : Five L) (s : Island L K a i) (low : subtotal K (spare L) < 20)
    (v : V L K x ≠ 0) : base L i a x := by
  obtain ⟨j,m⟩ : ∃ j, edge L K j x ≠ 0 := by
    apply Classical.byContradiction; intro h
    have z (j) : edge L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
    simp [V,z,sumI_zero] at v
  obtain ⟨n,g,t,u,_⟩ := top_edge s m
  intro k; split
  · exact s.fixed x (by omega) k (by assumption)
  next ck =>
    by_cases jk : j=k
    · subst k; exact u
    have ne : K (put x j none) ≠ 0 := by rw [s.closed x j g none,n]; decide
    have r := (relation s m).1.trans (rank_eq ck)
    have d := (transverse w s low ne t jk r).1
    rw [axis_put_other _ _ _ _ jk] at d; exact d

theorem row_sum (w : Five L) (s : Island L K a i)
    (low : subtotal K (spare L) < 20) (j) (bj : component L i j=1) (x)
    (off : mark L K j (put x j none) = 0) :
    allAt j (V L K) x ≤ 8 := by
  have b (k) : allAt j (edge L K k) x + 2*(if k=j then 1 else 0) ≤ 2*component L i k := by
    by_cases kj : k=j
    · subst k; simp [edge,allAt,sum4,sum3,bj,put_twice,off]
    rw [ite_eq_right kj,Nat.mul_zero,Nat.add_zero]
    by_cases ck : component L i k=0
    · have t (y) : edge L K k y=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (rel s y k) (by omega))
      simp [allAt,sum4,sum3,t]
    have sk : component L i k=1 := by unfold component at *; split <;> grind
    have e (u) : edge L K k (put x j u) ≤ mark L K k (put (put x k none) j u) := by
      rw [put_comm x k j _ _ kj]
      unfold edge; split
      · exact Nat.zero_le _
      exact Nat.le_refl _
    have m := Nat.add_le_add (e none) (Nat.add_le_add (Nat.add_le_add (e (some 0)) (e (some 1))) (e (some 2)))
    rw [sk,Nat.mul_one]
    exact Nat.le_trans m (cap_two w s low kj ((rank_eq ck).symm.trans (rank_eq (by omega : component L i j ≠ 0))) _)
  have e := sumI_mono b
  simp only [allAt,sum4,sum3,sumI_add,sumI_mul,sumI_delta] at e
  simp only [allAt,V,sum4,sum3]
  have := w i; omega

theorem low_row (w : Five L) (s : Island L K a i)
    (low : subtotal K (spare L) < 20) (j) (bj : component L i j=1) (x) :
    allAt j (W L K) x ≤ 8*allAt j (omegaV L i a) x + 4*allAt j (edge L K j) x + allAt j (Q L K i j) x := by
  by_cases ex : ∃ u, V L K (put x j u) ≠ 0
  · obtain ⟨u,n⟩ := ex
    have base0 := at_base w s low n
    have all (v : Fin 3) : omegaV L i a (put x j (some v)) = 1 := by
      apply ite_eq_left; intro l
      by_cases jl : j=l
      · subst l; simp [bj,axis_put_self]
      rw [axis_put_other _ _ _ _ jl,←axis_put_other x j l u jl]
      exact base0 l
    have vo : 3 ≤ allAt j (omegaV L i a) x := by simp [allAt,sum4,sum3,all]
    have vz : V L K (put x j none)=0 := by
      apply Classical.byContradiction; intro p
      have t := at_base w s low p j
      simp [bj,axis_put_self] at t
    have wz : W L K (put x j none)=0 := by simp [W,vz]
    have w1 := budget w s (put x j (some 0)); have w2 := budget w s (put x j (some 1))
    have w3 := budget w s (put x j (some 2))
    by_cases m : mark L K j (put x j none)=0
    · have sum := row_sum w s low j bj x m
      have small (v : Fin 3) (z : V L K (put x j (some v)) ≤ 2) :
          W L K (put x j (some v)) ≤ Q L K i j (put x j (some v)) := by
        simp only [Q,z,ite_true,bj,edge,put_twice,m,ite_self,Nat.sub_zero,Nat.mul_one]
        exact (budget w s _).2
      simp only [allAt,sum4,sum3] at vo sum ⊢
      have := small 0; have := small 1; have := small 2
      omega
    have e : mark L K j (put x j none)=1 := by unfold mark at *; split <;> grind
    have ge : allAt j (edge L K j) x=3 := by simp [allAt,sum4,sum3,edge,put_twice,e,axis_put_self]
    rw [allAt,sum4,sum3]; omega
  have z (u) : V L K (put x j u) = 0 := Classical.byContradiction fun e => ex ⟨_,e⟩
  simp [allAt,sum4,sum3,W,z]

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
