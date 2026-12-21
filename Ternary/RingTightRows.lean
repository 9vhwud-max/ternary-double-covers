import Ternary.RingTightBase
/-! Half credit for the unmarked productive rows. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG High
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem cross (w : Five L) (s : Island L K a i)
    (ok : ∀ y k, K y ≠ 0 → count L y=0 → serves L k y →
      axis y k=none ∧ ∀ j, j ≠ k → rank L j = rank L k → field L j y % 2 ≠ 1)
    (n : K x ≠ 0) (p : Marked L j x) (ne : j ≠ k) (eq : rank L j = rank L k) :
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

private theorem cap (w : Five L) (s : Island L K a i) (low : Clear L K)
    (ne : j ≠ k) (eq : rank L j = rank L k) (x : Window d) :
    allAt k (peg L K j) x ≤ 2 := by
  by_cases b : ∃ u, K (put x k u) ≠ 0 ∧ Marked L j (put x k u)
  · obtain ⟨u,n,p⟩ := b
    have ev := (cross w s low n p ne eq).2
    rw [put_twice,field_line _ _ _ _ ne,sum3] at ev
    have m (v) : peg L K j (put x k v) ≤ field L j (put x k v) % 2 := by
      unfold peg; split
      · next t => exact Nat.le_of_eq t.2.1.1.1.1.1.symm
      exact Nat.zero_le _
    have e : peg L K j (put x k none) = 0 := by
      have := m none; rw [field_line _ _ _ _ ne,sum3] at this; omega
    have := m (some 0); have := m (some 1); have := m (some 2)
    rw [allAt,sum4,sum3,e]; omega
  have z (u) : peg L K j (put x k u) = 0 := ite_eq_right (fun h => b ⟨u,h⟩)
  simp [allAt,sum4,sum3,z]

private theorem origin (w : Five L) (s : Island L K a i) (low : Clear L K)
    (v : hits L K x ≠ 0) : base L i a x := by
  obtain ⟨j,m⟩ : ∃ j, used L K j x ≠ 0 := by
    apply Classical.byContradiction; intro h
    have z (j) : used L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
    simp [hits,z,sumI_zero] at v
  obtain ⟨n,g,t,u,_⟩ := cert s m
  intro k; split
  · exact s.fixed x (by omega) k (by assumption)
  next ck =>
    by_cases jk : j=k
    · subst k; exact u
    have ne : K (put x j none) ≠ 0 := by rw [s.closed x j g none,n]; decide
    have r := (active_rel s m).1.trans (rank_eq ck)
    have d := (cross w s low ne t jk r).1
    rw [axis_put_other _ _ _ _ jk] at d; exact d

private theorem row_max (w : Five L) (s : Island L K a i)
    (low : Clear L K) (j) (bj : component L i j=1) (x)
    (off : peg L K j (put x j none) = 0) :
    allAt j (hits L K) x ≤ 8 := by
  have b (k) : allAt j (used L K k) x + 2*(if k=j then 1 else 0) ≤ 2*component L i k := by
    by_cases kj : k=j
    · subst k; simp [used,allAt,sum4,sum3,bj,put_twice,off]
    rw [ite_eq_right kj,Nat.mul_zero,Nat.add_zero]
    by_cases ck : component L i k=0
    · have t (y) : used L K k y=0 := by
        apply Classical.byContradiction; intro e
        have := (active_rel s e).2; omega
      simp [allAt,sum4,sum3,t]
    have sk : component L i k=1 := by unfold component at *; split <;> grind
    have e (u) : used L K k (put x j u) ≤ peg L K k (put (put x k none) j u) := by
      rw [put_comm x k j _ _ kj]
      unfold used; split
      · exact Nat.zero_le _
      exact Nat.le_refl _
    have m := Nat.add_le_add (e none) (Nat.add_le_add (Nat.add_le_add (e (some 0)) (e (some 1))) (e (some 2)))
    rw [sk,Nat.mul_one]
    exact Nat.le_trans m (cap w s low kj ((rank_eq ck).symm.trans (rank_eq (by omega : component L i j ≠ 0))) _)
  have e := sumI_mono b
  simp only [allAt,sum4,sum3,sumI_add,sumI_mul,sumI_delta] at e
  simp only [allAt,hits,sum4,sum3]
  have := w i; omega



/-- An ordinary point with marked incidence now scores one on a
productive but unmarked row. Marked rows score two, as do inactive
rows with at least three marked incidences at that point. -/
noncomputable def score (L : List (Box d)) (K : Window d → Nat) (i j : Fin d) (x : Window d) :=
  if hits L K x = 0 then 0 else
  if serves L j x then 1 + used L K j x else
  if 3 ≤ hits L K x then 2 * component L i j else 0

private theorem row_total (w : Five L) (s : Island L K a i)
    (low : Clear L K) (j) (bj : component L i j=1) (x) :
    3*allAt j (score L K i j) x ≤ 4*allAt j (omegaV L i a) x + 2*allAt j (used L K j) x := by
  have result (u) (o : hits L K (put x j u) = 0) : score L K i j (put x j u) = 0 := ite_eq_left o
  by_cases ex : ∃ u, hits L K (put x j u) ≠ 0
  · obtain ⟨u,n⟩ := ex
    have base0 := origin w s low n
    have all (v : Fin 3) : omegaV L i a (put x j (some v)) = 1 := by
      apply ite_eq_left; intro l
      by_cases jl : j=l
      · subst l; simp [bj,axis_put_self]
      rw [axis_put_other _ _ _ _ jl,←axis_put_other x j l u jl]
      exact base0 l
    have vo : 3 ≤ allAt j (omegaV L i a) x := by simp [allAt,sum4,sum3,all]
    have vz : hits L K (put x j none)=0 := by
      apply Classical.byContradiction; intro p
      have t := origin w s low p j
      simp [bj,axis_put_self] at t
    rw [allAt,sum4,sum3,result _ vz]
    by_cases m : peg L K j (put x j none)=0
    · by_cases g : serves L j x
      · have z (v : Fin 3) : score L K i j (put x j (some v)) ≤ 1 := by
          simp [score,keep g,used,m,put_twice]; split <;> omega
        have := z 0; have := z 1; have := z 2; omega
      have off (v : Fin 3) : ¬serves L j (put x j (some v)) := fun e => g
        (by simpa only [put_twice,put_back] using keep e (axis x j))
      have h := row_max w s low j bj x m
      rw [allAt,sum4,sum3] at h
      have z (v : Fin 3) :
          score L K i j (put x j (some v)) ≤
          (if 3 ≤ hits L K (put x j (some v)) then 2 else 0) := by
        simp only [score,ite_eq_right (off v),bj,Nat.mul_one]; split <;> omega
      have a0 := z 0; have a1 := z 1; have a2 := z 2
      split at a0 <;> split at a1 <;> split at a2 <;> omega
    have e : peg L K j (put x j none)=1 := by unfold peg at *; split <;> grind
    have ge : allAt j (used L K j) x=3 := by simp [allAt,sum4,sum3,used,put_twice,e,axis_put_self]
    have z (v : Fin 3) : score L K i j (put x j (some v)) ≤ 2 := by
      simp only [score,used,axis_put_self,reduceCtorEq,ite_false,put_twice,e,bj]
      (repeat' split) <;> omega
    have := z 0; have := z 1; have := z 2; omega
  have z (u) : score L K i j (put x j u) = 0 := result u (Classical.byContradiction fun e => ex ⟨_,e⟩)
  simp [allAt,sum4,sum3,z]

theorem rows (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0) :
    census 1 1 (fun x => sumI (fun j => score L K i j x)) ≤ 1620 + 2*peaks L K := by
  have small : Clear L K := by
    intro y k n z g
    refine ⟨High.star h s m b n z g,?_⟩
    intro j ne eq od
    exact ne (High.only s m n z ⟨⟨od,fun l p => by rw [eq]; exact g.1.2 l p⟩,
      axis y j,by rw [put_back,z]⟩ g)
  have row (j) : 3*census 1 1 (score L K i j) ≤ 972 * component L i j +
      2*census 1 1 (used L K j) := by
    by_cases u : component L i j = 1
    · have t := census_mono 1 1 (row_total w s small j u)
      simp only [census_add,census_mul,average] at t
      have := vol a w i; rw [u]; omega
    have v : component L i j = 0 := by unfold component at u ⊢; split <;> grind
    have p (x) : score L K i j x = 0 := by
      by_cases n : hits L K x = 0
      · exact ite_eq_left n
      have k : K x ≠ 0 := by intro m; have := weight s x; simp [m] at this; contradiction
      have off : ¬ serves L j x := by
        intro g
        have r := (fixed_outside s.direction (s.connected _ k)).2 j g
        have : component L i j = 1 := ite_eq_left (same_component r.symm)
        contradiction
      simp [score,off,v]
    simp [funext p,census_const]
  have z := sumI_mono row
  rw [sumI_mul,sumI_add,sumI_mul,sumI_mul,←census_sumI 1 1 (used L K),
    ←census_sumI 1 1 (score L K i)] at z
  change _ ≤ _ + 2*census 1 1 (hits L K) at z
  rw [tally] at z; have := w i; omega

end Ternary.Active.Refine.Foot.Offset.RingTight
