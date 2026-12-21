import Ternary.HubCycles
import Ternary.HubBoxCycle
import Ternary.JunctionRigid

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

def Extra (L : List (Box d)) (x : Window d) (b c t : Box d) :=
  t ∈ L ∧ t ≠ b ∧ t ≠ c ∧ (∀ l e, Third L x b c l e → t ≠ e) ∧
  ∃ i j k, Triangle L x b i j k ∧ t ∈ atPoint L (flip b (flip b (flip b x i) j) k) ∧
    ∀ l, edge (axis t l) (axis x l) = 0 ↔ l=i ∨ l=j ∨ l=k

/-- A catalogue can use representatives, even when the cover repeats
boxes: only the rejected central coordinates have to agree. -/
def Represents (L : List (Box d)) (x : Window d) (b c : Box d) (D : List (Box d)) :=
  ∀ t, Extra L x b c t → ∃ s ∈ D,
    ∀ l, edge (axis t l) (axis x l) = 0 ↔ edge (axis s l) (axis x l) = 0

noncomputable def hit3 (L : List (Box d)) (x : Window d) (b : Box d)
    (i j k : Fin d) (t : Box d) :=
  if Triangle L x b i j k ∧ (∀ l, edge (axis t l) (axis x l) = 0 ↔ l=i ∨ l=j ∨ l=k)
    then 1 else 0

private theorem at_least {D : List (Box d)} (f : Box d → Nat) (m : t ∈ D) :
    f t ≤ total D f := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem represented (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) {D : List (Box d)}
    (catalogue : Represents L x b c D) (i j k : Fin d) :
    (if Triangle L x b i j k then 1 else 0) ≤ total D (hit3 L x b i j k) := by
  split
  · rename_i h
    obtain ⟨a,r,v,ij,jk,ki,u,y,z⟩ := h
    have active {i j} (v : vote L (flip b x i) j = 1) : serves L j (flip b x i) := by
      unfold vote at v; split at v <;> simp_all
    obtain ⟨t,m,s⟩ := cycle_box cov w p n rb rc qb qc a r v ij jk ki (active u) (active y) (active z)
    obtain ⟨g,l,old⟩ := fresh p ij s
    have ex : Extra L x b c t :=
      ⟨(Carrier.marked.mp m).1,g,l,old,i,j,k,⟨a,r,v,ij,jk,ki,u,y,z⟩,m,s⟩
    obtain ⟨t',m',set⟩ := catalogue t ex
    apply Nat.le_trans _ (at_least _ m')
    apply Nat.le_of_eq
    exact (ite_eq_left (show Triangle L x b i j k ∧ _ from
      ⟨⟨a,r,v,ij,jk,ki,u,y,z⟩,fun l => (set l).symm.trans (s l)⟩)).symm
  exact Nat.zero_le _

private theorem point_sum {f : Fin d → Nat} (a : Fin d)
    (one : ∀ i, f i ≤ 1) (only : ∀ i, f i ≠ 0 → i=a) : sumI f ≤ 1 := by
  have m (i) : f i ≤ if i=a then 1 else 0 := by
    split
    · exact one i
    rename_i ne; have : f i = 0 := by
      apply Classical.byContradiction;intro h;exact ne (only i h)
    omega
  simpa only [sumI_delta] using sumI_mono m

theorem capacity3 (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) (t : Box d) :
    sumI (fun i => sumI (fun j => sumI (fun k => hit3 L x b i j k t))) ≤ 3 := by
  let f := fun i j k => hit3 L x b i j k t
  have row (i : Fin d) : sumI (fun j => sumI (f i j)) ≤ 1 := by
    by_cases has : ∃ j k, f i j k ≠ 0
    case neg =>
      have zz (j k) : f i j k = 0 := by
        apply Classical.byContradiction;intro u; exact has ⟨j,k,u⟩
      simp [fun j => funext (zz j),sumI_zero]
    obtain ⟨u,v,fst⟩ := has
    have fixed (j k) (e : f i j k ≠ 0) : j=u ∧ k=v := by
      unfold f hit3 at e fst
      split at fst <;> try contradiction
      split at e <;> try contradiction
      rename_i h r
      obtain ⟨⟨a,_,g,_,_,z,_,_,o⟩,m⟩ := h
      obtain ⟨⟨_,_,_,ij,jk,ki,y,_,_⟩,b'⟩ := r
      have wj := (m j).mp ((b' j).mpr (.inr (.inl rfl)))
      have wk := (m k).mp ((b' k).mpr (.inr (.inr rfl)))
      have tr := tournament cov w p n rb rc qb qc a g z.symm
      have jj : j=u := by rcases wj with e|e|e <;> first | exact e | subst j;omega
      grind
    apply point_sum u
    · intro j
      apply point_sum v
      · intro k;unfold f hit3;split <;> omega
      exact fun k e => (fixed j k e).2
    intro j h
    apply Classical.byContradiction;intro a
    have zero (k) : f i j k = 0 := by
      apply Classical.byContradiction;intro e;exact a (fixed j k e).1
    exact h (by rw [funext zero,sumI_zero])
  by_cases has : ∃ i j k, f i j k ≠ 0
  case neg =>
    have zz (i j k) : f i j k = 0 := by
      apply Classical.byContradiction; intro e;exact has ⟨i,j,k,e⟩
    change sumI (fun i => sumI (fun j => sumI (f i j))) ≤ 3
    simp [fun i j => funext (zz i j),sumI_zero]
  obtain ⟨a,u,v,r⟩ := has
  have cost (i) : sumI (fun j => sumI (f i j)) ≤
      (if i=a then 1 else 0)+(if i=u then 1 else 0)+(if i=v then 1 else 0) := by
    by_cases c : i=a ∨ i=u ∨ i=v
    · have := row i; split <;> split <;> split <;> omega
    have zz (j k) : f i j k = 0 := by
      unfold f hit3 at r ⊢
      split at r <;> try contradiction
      rename_i h
      split
      · rename_i m;exact (c ((h.2 i).mp ((m.2 i).mpr (.inl rfl)))).elim
      rfl
    simp [fun j => funext (zz j),sumI_zero]
  have z := sumI_mono cost
  rw [sumI_add,sumI_add,sumI_delta,sumI_delta,sumI_delta] at z
  exact z

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
