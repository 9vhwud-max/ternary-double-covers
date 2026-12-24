import Ternary.TiliaBlock

/-! Select a component at which all outside anchors agree. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

noncomputable def charge (J : Ax) (p x : W) := if Agree J x p then 0 else 1

theorem least (P : Nat → Prop) (p : ∃ n, P n) : ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n,h⟩ := p
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : ∃ i, i < n ∧ P i
    · obtain ⟨i,t,r⟩ := z; exact ih i t r
    · exact ⟨n,h,fun i r => Nat.le_of_not_gt (fun q => z ⟨i,q,r⟩)⟩

theorem strict {f g : W → Nat} (le : ∀ u ∈ L, f u ≤ g u)
    (hx : x ∈ L) (w : f x < g x) : total L f < total L g := by
  obtain ⟨K,e⟩ := (List.singleton_sublist.mpr hx).exists_perm_append
  have z : total K f ≤ total K g := total_le K f g fun u hu =>
    le u (e.mem_iff.mpr (List.mem_append.mpr (.inr hu)))
  rw [total_perm e,total_perm e g]
  simp only [List.singleton_append,total_cons]
  omega

structure Candidate (I : Ax) (L : Fam) (J : Ax) (p : W) : Prop where
  block : Block I L J
  gate : ∃ k ∈ I, k ∉ J ∧ ∃ c, Anchor L J k p c

structure Leaf (I : Ax) (L : Fam) (J : Ax) (p : W) : Prop extends Candidate I L J p where
  min : ∀ K q, Candidate I L K q → total L (charge J p) ≤ total L (charge K q)

theorem find_leaf (cl : Closed I L) (z : ¬Complete I L) :
    ∃ J p, Leaf I L J p := by
  have start : ∃ J p, Candidate I L J p := by
    apply Classical.byContradiction;intro no
    apply z
    intro i hi k hk ki
    obtain ⟨J,g,mem⟩ := component cl hi
    by_cases e : k ∈ J
    · exact g.complete i mem k e ki
    obtain ⟨p,v,a⟩ := g.anchor hk e
    exact False.elim (no ⟨J,p,g,k,hk,e,v,a⟩)
  let P (n) := ∃ J p, Candidate I L J p ∧ total L (charge J p) = n
  obtain ⟨J,p,r⟩ := start
  obtain ⟨_,⟨K,q,w,rfl⟩,u⟩ := least P ⟨_,J,p,r,rfl⟩
  exact ⟨K,q,w,fun U s f => u _ ⟨U,s,f,rfl⟩⟩

theorem Leaf.same (v : Leaf I L J p) (cl : Closed I L) (live : Live I L)
    (hl : l ∈ I) (out : l ∉ J) (f : Anchor L J l q c) : Agree J p q := by
  intro i hi
  apply Classical.byContradiction;intro ne
  have ik := v.block.sub hi
  obtain ⟨K,w,ml⟩ := component cl hl
  have no : i ∉ K := by
    intro mem
    have li : l ≠ i := by intro eq;subst l;contradiction
    exact v.block.separate i hi l hl out (w.complete i mem l ml li)
  obtain ⟨u,b,a⟩ := w.anchor ik no
  have same := centre_eq (live l hl) (a l ml) (f i hi).symm
  have ge := v.min K u ⟨w,i,ik,no,b,a⟩
  obtain ⟨t,tp,tq⟩ := third (p i) (q i)
  obtain ⟨x,hx,xi⟩ := live i ik t
  apply Nat.not_lt_of_ge ge
  refine strict ?_ hx ?_
  · intro y hy
    unfold charge
    by_cases e : Agree J y p
    · have gy : Agree K y u := a.pinned hy (by rw [same,e i hi];exact ne)
      rw [ite_eq_left e,ite_eq_left gy];decide
    · rw [ite_eq_right e];split <;> decide
  · have old : ¬Agree J x p := fun e => tp (xi.symm.trans (e _ hi))
    have kill := a.pinned hx (by rw [same,xi];exact tq)
    unfold charge;rw [ite_eq_left kill,ite_eq_right old];decide

end Ternary.Tilia
