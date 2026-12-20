import Ternary.ForkExampleRows

/-! Transfer the five-dimensional table to zero-price tickets in
the leading-star layer of the actual six-dimensional completion. -/
namespace Ternary.Active.Refine.Cascade.Adapt.Example
open Chart Lower Outer Foot.Mixed SupportCode
open scoped Classical
variable {i : Fin 5} {x : Window 5} {A : Fin 6 → Prop}

private theorem odd_line (j : Fin 5) (w : Window 5) :
    field realCover j.succ (none,w) % 2 = 1 ↔ allAt j (count B) w = 6 := by
  have t := realLine j w
  have a (u) : (count B (put w j u) = 0 ∨ count B (put w j u) = 2) ∧
      2 * count B (put w j u) ≤ allAt j (count B) w :=
    ⟨zero_or_two _,Foot.doubled B j w u⟩
  have e := a none; have f := a (some 0); have g := a (some 1); have k := a (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

private theorem unique (z : count B x = 0) (r : allAt i (count B) x = 6)
    {j : Fin 5} (q : allAt j (count B) x = 6) : j=i := by
  apply Classical.byContradiction; intro ne
  have bound (t : Fin 5) : (if t=j then 1 else 0) + (if t=i then 1 else 0) ≤
      if allAt t (count B) x = 6 then 1 else 0 := by
    by_cases h : t=j
    · subst t; simp [ne,q]
    by_cases g : t=i
    · subst t; simp [Ne.symm ne,r]
    simp [h,g]
  have h := sumI_mono bound
  rw [sumI_add,sumI_delta,sumI_delta] at h
  change 1+1 ≤ degreeOf (count B) x at h
  rw [Foot.Mixed.count_eq,fast] at z
  rw [(profile x).2 (by omega),member x i r] at h
  exact Nat.not_succ_le_self 1 h

private theorem leading {M : List (Box 6)} (cov : Double M) (z : count M (none,x) = 0)
    (s : axis x i = none) (a : field M i.succ (none,x) % 2 = 1)
    (u : ∀ k : Fin 5, field M k.succ (none,x) % 2 = 1 → k = i) :
    field M 0 (none,x) % 2 = 0 := by
  have r (k : Fin 5) : term M (none,x) k.succ % 2 = (if k=i then 1 else 0) % 2 := by
    change (if axis x k = none then field M k.succ (none,x) else 0) % 2 = _
    by_cases e : k=i
    · subst k; simp [s,a]
    have v : field M k.succ (none,x) % 2 ≠ 1 := fun p => e (u k p)
    rw [ite_eq_right e]
    split <;> omega
  have b := mod_sum (g:=fun k => if k=i then 1 else 0) r
  rw [sumI_delta] at b
  have c : count M (none,x) % 4 + 2 * carry M (none,x) = 2 :=
    carry_formula cov _
  rw [z] at c
  change 0 + 2 * ((field M 0 (none,x) +
    sumI (fun k : Fin 5 => term M (none,x) k.succ)) % 2) = 2 at c
  omega

theorem single (z : count B x = 0) (s : axis x i = none)
    (r : allAt i (count B) x = 6) (j : Fin 6) (o : field realCover j (none,x) % 2 = 1) :
    j=i.succ := by
  have u (k : Fin 5) (v : field realCover k.succ (none,x) % 2 = 1) : k=i :=
    unique z r ((odd_line k x).mp v)
  by_cases b : j=0
  · subst j
    have m := leading realDouble ((realStar x).trans z) s ((odd_line i x).mpr r) u
    omega
  obtain ⟨k,rfl⟩ : ∃ k : Fin 5, j = k.succ := by
    cases j using Fin.cases with
    | zero => exact False.elim (b rfl)
    | succ k => exact ⟨k,rfl⟩
  rw [u k o]

private theorem live {k : Fin 5} (a : A k.succ) (q : allAt k (count B) x = 6) :
    Live realCover A k.succ (none,x) := by
  have m (j) : rank realCover k.succ ≤ rank realCover j := by
    cases j using Fin.cases with
    | zero => exact Nat.le_of_lt (realStrict k)
    | succ j => exact Nat.le_of_eq (realRank k j)
  have t : ∃ u, count B (put x k u) = 0 := by
    apply Classical.byContradiction
    intro no
    have h (u) : count B (put x k u) = 2 :=
      (zero_or_two _).resolve_left (fun e => no ⟨u,e⟩)
    simp [allAt,sum4,sum3,h] at q
  obtain ⟨u,z⟩ := t
  exact ⟨⟨a,(odd_line _ _).mpr q,fun j _ _ => m j⟩,u,(realStar _).trans z⟩

private theorem other (z : count B x = 2) (i : Fin 5) :
    ∃ k, k ≠ i ∧ allAt k (count B) x = 6 := by
  apply Classical.byContradiction
  intro no
  have row (k : Fin 5) : (if allAt k (count B) x = 6 then 1 else 0) ≤
      if k=i then 1 else 0 := by
    split
    · rename_i q
      have h : k=i := Classical.byContradiction (fun ne => no ⟨k,ne,q⟩)
      simp [h]
    exact Nat.zero_le _
  have t := sumI_mono row
  rw [sumI_delta] at t
  rw [Foot.Mixed.count_eq,fast] at z
  have e := ((profile x).1 (by omega)).1
  exact Nat.not_le_of_lt e t

/-- Directly computable predicate using the previously verified table. -/
def seed (i : Fin 5) (x : Window 5) :=
  if axis x i = none ∧ fast x = 0 then Foot.Mixed.flag i x else 0

theorem seed_iff : seed i x ≠ 0 ↔
    axis x i = none ∧ count B x = 0 ∧ allAt i (count B) x = 6 := by
  rw [seed,Foot.Mixed.flag_eq,← Foot.Mixed.count_eq]
  split <;> simp_all

private theorem children (s : axis x i = none) (z : count B x = 0)
    (r : allAt i (count B) x = 6) (v : Fin 3) : count B (put x i (some v)) = 2 := by
  have t : put x i none = x := by rw [←s,put_back]
  have a := zero_or_two (put x i (some 0))
  have b := zero_or_two (put x i (some 1))
  have c := zero_or_two (put x i (some 2))
  rw [allAt,sum4,sum3,t,z] at r
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with e|e|e <;> subst v <;> omega

theorem free (c : Cut41 realCover A) (o : ¬A i.succ) (m : seed i x ≠ 0) :
    ticket realCover A i.succ (none,x) = 1 ∧
    paid (ticket realCover A) (bank realCover A) (none,x) = 0 ∧
    stuck realCover A (none,x) = 1 := by
  obtain ⟨s,z,r⟩ := seed_iff.mp m
  apply zero_ticket o ((realStar x).trans z) ((odd_line _ _).mpr r) (single z s r)
  intro u
  cases u with
  | none =>
    left
    change (none,put x i none) = (none,x)
    rw [←s,put_back]
  | some v =>
    right
    have t := children s z r v
    obtain ⟨k,ne,p⟩ := other t i
    exact ⟨(realStar _).trans t,k.succ,live (retained c o k ne) p⟩

theorem touch (c : Cut41 realCover A) (o : ¬A i.succ) (m : seed i x ≠ 0)
    (k : Fin 5) (ne : k ≠ i) (q : ∃ v, Foot.Mixed.flag k (put x i (some v)) = 1) :
    Contact realCover A (none,x) i.succ k.succ := by
  obtain ⟨s,z,r⟩ := seed_iff.mp m
  obtain ⟨v,p⟩ := q
  rw [Foot.Mixed.flag_eq] at p
  have e : allAt k (count B) (put x i (some v)) = 6 := by
    split at p
    · next yes => exact yes
    exact False.elim (Nat.zero_ne_one p)
  have g := live (retained c o k ne) e
  have b := (odd_line k _).mpr e
  have t : field realCover k.succ (none,x) % 2 ≠ 1 :=
    fun odd => ne (unique z r ((odd_line _ _).mp odd))
  refine ⟨⟨(none,x),some v,(odd_line _ _).mpr r,?_⟩,some v,
    (realStar _).trans (children s z r v),g⟩
  exact fun a => t (a.symm.trans b)

end Ternary.Active.Refine.Cascade.Adapt.Example
