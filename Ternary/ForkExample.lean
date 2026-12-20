import Ternary.ForkExampleTable

/-! A four-target obstruction for every width-(4,1) cut. -/
namespace Ternary.Active.Refine.Cascade.Adapt.Example
open Chart Lower Foot.Mixed
open scoped Classical
variable {A : Fin 6 → Prop} {i : Fin 5} {x : Window 5}

/-- The hole is lone in the entire six-dimensional cover. -/
def Free (A : Fin 6 → Prop) (i : Fin 5) (w : Window 6) :=
  count realCover w = 0 ∧
  (∀ j, field realCover j w % 2 = 1 → j=i.succ) ∧
  ticket realCover A i.succ w = 1 ∧
  paid (ticket realCover A) (bank realCover A) w = 0 ∧
  stuck realCover A w = 1

theorem seed_free (c : Cut41 realCover A) (o : ¬A i.succ) (r : seed i x ≠ 0) :
    Free A i (none,x) := by
  obtain ⟨s,z,q⟩ := seed_iff.mp r
  exact ⟨(realStar _).trans z,single z s q,free c o r⟩

/-- A single issuing hole contacts every other axis in its own component. -/
def Full (A : Fin 6 → Prop) (i : Fin 5) (w : Window 6) :=
  Free A i w ∧
  ∀ k : Fin 5, k ≠ i → Contact realCover A w i.succ k.succ

theorem rich_full (c : Cut41 realCover A) (o : ¬A i.succ) (r : rich i x ≠ 0) :
    Full A i (none,x) := by
  unfold rich at r
  split at r
  · rename_i m
    split at r
    · rename_i h
      exact ⟨seed_free c o m,fun k ne => touch c o m k ne (h k ne)⟩
    contradiction
  contradiction

theorem count_free (c : Cut41 realCover A) (o : ¬A i.succ) :
    minimum i ≤ census 1 1 (fun w => if Free A i w then 1 else 0) := by
  rw [←number]
  conv => rhs; rw [census]
  apply census_mono
  intro y
  by_cases z : seed i y = 0
  · rw [z]; exact Nat.zero_le _
  have p : seed i y ≤ 1 := by
    rw [seed,Foot.Mixed.flag_eq]
    split
    · split <;> decide
    decide
  simp only [ite_eq_left (seed_free c o z),Nat.one_mul]
  exact Nat.le_trans p (Nat.le_add_right _ _)

theorem count_stuck (c : Cut41 realCover A) (o : ¬A i.succ) :
    minimum i ≤ census 1 1 (stuck realCover A) := by
  apply Nat.le_trans (count_free c o)
  apply census_mono
  intro w
  split
  · next e => exact Nat.le_of_eq e.2.2.2.2.symm
  exact Nat.zero_le _

theorem count_full (c : Cut41 realCover A) (o : ¬ A i.succ) :
    minimumRich i ≤ census 1 1 (fun w => if Full A i w then 1 else 0) := by
  rw [←number_rich]
  conv => rhs; rw [census]
  apply census_mono
  intro y
  by_cases z : rich i y = 0
  · rw [z]; exact Nat.zero_le _
  have p : rich i y ≤ 1 := by
    unfold rich
    split
    · split <;> decide
    decide
  simp only [ite_eq_left (rich_full c o z),Nat.one_mul]
  exact Nat.le_trans p (Nat.le_add_right _ _)

theorem every_cut (c : Cut41 realCover A) :
    18 ≤ census 1 1 (stuck realCover A) ∧
    ∃ i : Fin 5, ¬ A i.succ ∧
      18 ≤ census 1 1 (fun w => if Full A i w then 1 else 0) ∧
      ∃ w, Full A i w := by
  obtain ⟨j,p⟩ := missing c
  obtain ⟨w,h⟩ := plentiful j
  refine ⟨Nat.le_trans ?_ (count_stuck c p),j,p,Nat.le_trans ?_ (count_full c p),
    (none,w),rich_full c p h⟩
  · exact (by decide : ∀ k, 18 ≤ minimum k) j
  exact (by decide : ∀ k, 18 ≤ minimumRich k) j

theorem four_targets (j : Fin 5) : Cut41 realCover (except j) ∧
    ∃ w, Full (except j) j w := by
  obtain ⟨w,h⟩ := plentiful j
  exact ⟨valid j,(none,w),rich_full (valid j) (fun t => t rfl) h⟩

theorem actual_fork (j : Fin 5) : Fork realCover j.succ := by
  obtain ⟨c,w,⟨_,_,_,_,e⟩,_⟩ := four_targets j
  have b : stuck realCover (except j) w ≠ 0 := by rw [e]; decide
  obtain ⟨t,k,l,off,a,d,ne,tk,q,r⟩ := two_targets realDouble b
  have u : t=j.succ := Classical.byContradiction off
  subst t
  exact ⟨except j,w,k,l,c,b,off,a,d,ne,tk,q,r⟩

theorem realization :
    Double realCover ∧ realCover.length = 183 ∧ Five realCover ∧
    ∃ i, sumI (component realCover i) = 5 ∧
      ∀ j, rank realCover j = rank realCover i → Fork realCover j := by
  let k : Fin 5 := 0
  refine ⟨realDouble,realSize,realFive,k.succ,size_tail k,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    intro e
    exact False.elim (Nat.ne_of_lt (realStrict k) e.symm)
  | succ j => exact fun _ => actual_fork j

end Ternary.Active.Refine.Cascade.Adapt.Example
