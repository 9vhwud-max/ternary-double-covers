import Ternary.HighCharge
/-! Count maximal lines via transverse parity at simple early holes. -/
namespace Ternary.Active.Refine.Foot.Offset.High
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem cross (w : Five L) (s : Island L K a i)
    (ok : ∀ y k, K y ≠ 0 → count L y=0 → serves L k y →
      axis y k=none ∧ ∀ j, j ≠ k → rank L j = rank L k → field L j y % 2 ≠ 1)
    (n : K x ≠ 0) (p : Top L j x) (ne : j ≠ k) (eq : rank L j = rank L k) :
    axis x k ≠ none ∧ field L j (put x k none) % 2 = 0 := by
  obtain ⟨_,u,hb⟩ := rivalry w p.1.1 ne (same_component eq)
  obtain ⟨v,z⟩ := hb.2
  have nz : K (put (put x j u) k v) ≠ 0 := by
    rw [s.closed _ _ hb,s.closed _ _ p.1.1.1]; exact n
  obtain ⟨e,b⟩ := ok _ _ nz z (keep hb v)
  rw [axis_put_self] at e; subst v
  refine ⟨?_,?_⟩
  · intro ax
    rw [put_comm _ _ _ _ _ ne,←ax,put_back] at z
    cases u with
    | none =>
      rw [←p.1.2.1,put_back] at hb
      exact ne (p.1.2.2 k hb.1.1).symm
    | some u => have := pos_of_pure p.1 u; omega
  have ev := b j ne eq
  rw [put_comm _ _ _ _ _ ne,field_self] at ev
  omega

def Clear (L : List (Box d)) (K : Window d → Nat) :=
  ∀ y k, K y ≠ 0 → count L y=0 → serves L k y →
    axis y k=none ∧ ∀ j, j ≠ k → rank L j = rank L k → field L j y % 2 ≠ 1

private theorem cap (w : Five L) (s : Island L K a i) (low : Clear L K)
    (ne : j ≠ k) (eq : rank L j = rank L k) (x : Window d) :
    allAt k (mark L K j) x ≤ 2 := by
  by_cases b : ∃ u, K (put x k u) ≠ 0 ∧ Top L j (put x k u)
  · obtain ⟨u,n,p⟩ := b
    have ev := (cross w s low n p ne eq).2
    rw [put_twice,field_line _ _ _ _ ne,sum3] at ev
    have m (v) : mark L K j (put x k v) ≤ field L j (put x k v) % 2 := by
      unfold mark; split
      · next t => exact Nat.le_of_eq t.2.1.1.1.1.1.symm
      exact Nat.zero_le _
    have e : mark L K j (put x k none) = 0 := by
      have := m none; rw [field_line _ _ _ _ ne,sum3] at this; omega
    have := m (some 0); have := m (some 1); have := m (some 2)
    rw [allAt,sum4,sum3,e]; omega
  have z (u) : mark L K j (put x k u) = 0 := ite_eq_right (fun h => b ⟨u,h⟩)
  simp [allAt,sum4,sum3,z]

private theorem origin (w : Five L) (s : Island L K a i) (low : Clear L K)
    (v : V L K x ≠ 0) : base L i a x := by
  obtain ⟨j,m⟩ : ∃ j, Contact.edge L K j x ≠ 0 := by
    apply Classical.byContradiction; intro h
    have z (j) : Contact.edge L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
    simp [V,z,sumI_zero] at v
  obtain ⟨n,g,t,u,_⟩ := top_edge s m
  intro k; split
  · exact s.fixed x (by omega) k (by assumption)
  next ck =>
    by_cases jk : j=k
    · subst k; exact u
    have ne : K (put x j none) ≠ 0 := by rw [s.closed x j g none,n]; decide
    have r := (relation s m).1.trans (rank_eq ck)
    have d := (cross w s low ne t jk r).1
    rw [axis_put_other _ _ _ _ jk] at d; exact d

private theorem row_max (w : Five L) (s : Island L K a i)
    (low : Clear L K) (j) (bj : component L i j=1) (x)
    (off : mark L K j (put x j none) = 0) :
    allAt j (V L K) x ≤ 8 := by
  have b (k) : allAt j (Contact.edge L K k) x + 2*(if k=j then 1 else 0) ≤ 2*component L i k := by
    by_cases kj : k=j
    · subst k; simp [Contact.edge,allAt,sum4,sum3,bj,put_twice,off]
    rw [ite_eq_right kj,Nat.mul_zero,Nat.add_zero]
    by_cases ck : component L i k=0
    · have t (y) : Contact.edge L K k y=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (rel s y k) (by omega))
      simp [allAt,sum4,sum3,t]
    have sk : component L i k=1 := by unfold component at *; split <;> grind
    have e (u) : Contact.edge L K k (put x j u) ≤ mark L K k (put (put x k none) j u) := by
      rw [put_comm x k j _ _ kj]
      unfold Contact.edge; split
      · exact Nat.zero_le _
      exact Nat.le_refl _
    have m := Nat.add_le_add (e none) (Nat.add_le_add (Nat.add_le_add (e (some 0)) (e (some 1))) (e (some 2)))
    rw [sk,Nat.mul_one]
    exact Nat.le_trans m (cap w s low kj ((rank_eq ck).symm.trans (rank_eq (by omega : component L i j ≠ 0))) _)
  have e := sumI_mono b
  simp only [allAt,sum4,sum3,sumI_add,sumI_mul,sumI_delta] at e
  simp only [allAt,V,sum4,sum3]
  have := w i; omega


private theorem row_total (w : Five L) (s : Island L K a i)
    (low : Clear L K) (j) (bj : component L i j=1) (x) :
    3*allAt j (V L K) x ≤ 8*allAt j (omegaV L i a) x + 3*allAt j (Contact.edge L K j) x := by
  by_cases ex : ∃ u, V L K (put x j u) ≠ 0
  · obtain ⟨u,n⟩ := ex
    have base0 := origin w s low n
    have all (v : Fin 3) : omegaV L i a (put x j (some v)) = 1 := by
      apply ite_eq_left; intro l
      by_cases jl : j=l
      · subst l; simp [bj,axis_put_self]
      rw [axis_put_other _ _ _ _ jl,←axis_put_other x j l u jl]
      exact base0 l
    have vo : 3 ≤ allAt j (omegaV L i a) x := by simp [allAt,sum4,sum3,all]
    have vz : V L K (put x j none)=0 := by
      apply Classical.byContradiction; intro p
      have t := origin w s low p j
      simp [bj,axis_put_self] at t

    by_cases m : mark L K j (put x j none)=0
    · have := row_max w s low j bj x m; omega
    have e : mark L K j (put x j none)=1 := by unfold mark at *; split <;> grind
    have ge : allAt j (Contact.edge L K j) x=3 := by simp [allAt,sum4,sum3,Contact.edge,put_twice,e,axis_put_self]
    have p : Top L j (put x j none) := by
      unfold mark at e; split at e
      · rename_i hp; exact hp.2
      omega
    have u := Refine.pressure _ p.1.1.1 p.1.1.2.1
    rw [p.1.1.2.2.1,p.1.1.2.2.2.1] at u
    simp only [allAt,sum4,sum3,put_twice,p.1.1.2.2.1] at u
    have v (t : Fin 3) :
        V L K (put x j (some t)) ≤ crowd L (put x j (some t)) := by
      by_cases z : V L K (put x j (some t)) = 0
      · omega
      have b := band w s z
      have r := Contact.total s (put x j (some t))
      simp [b.1,occupied,b.2.1] at r; omega
    have := v 0; have := v 1; have := v 2
    rw [ge,allAt,sum4,sum3]; omega
  have z (u) : V L K (put x j u) = 0 := Classical.byContradiction fun e => ex ⟨_,e⟩
  simp [allAt,sum4,sum3,z]

theorem peak (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0) :
    T L K ≤ 270 := by
  have small : Clear L K := by
    intro y k n z g
    refine ⟨star h s m b n z g,?_⟩
    intro j ne eq od
    exact ne (only s m n z ⟨⟨od,fun l p => by rw [eq]; exact g.1.2 l p⟩,
      axis y j,by rw [put_back,z]⟩ g)
  have row (j) : (9*T L K)*component L i j ≤ 1944 * component L i j +
      3*census 1 1 (Contact.edge L K j) := by
    by_cases u : component L i j = 1
    · have t := census_mono 1 1 (row_total w s small j u)
      simp only [census_add,census_mul,average,(Contact.tally (K:=K) w).1] at t
      have := vol a w i; rw [u,Nat.mul_one]; omega
    have v : component L i j = 0 := by unfold component at u ⊢; split <;> grind
    simp [v]
  by_cases e : ∃ x, V L K x ≠ 0
  · obtain ⟨x,b⟩ := e
    obtain ⟨j,m⟩ : ∃ j, Contact.edge L K j x ≠ 0 := by
      apply Classical.byContradiction; intro h
      have z (j) : Contact.edge L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
      simp [V,z,sumI_zero] at b
    have eq := Nat.le_antisymm (w i) (relation s m).2.2
    have z := sumI_mono row
    rw [sumI_mul,sumI_add,sumI_mul,sumI_mul,eq,←census_sumI 1 1 (Contact.edge L K)] at z
    change _ ≤ _ + 3*census 1 1 (V L K) at z
    rw [(Contact.tally (K:=K) w).1] at z; omega
  have z (x) : V L K x = 0 := Classical.byContradiction (fun h => e ⟨_,h⟩)
  have t := (Contact.tally (K:=K) w).1
  rw [funext z,census_const,Nat.zero_mul] at t; omega


end Ternary.Active.Refine.Foot.Offset.High
