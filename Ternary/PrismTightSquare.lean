import Ternary.PrismTightPoint
namespace Ternary.Active.Refine.Foot.Offset.PrismT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem other (x : Window d) (j : Fin d) (c : 2 ≤ crowd L x) :
    ∃ k, k ≠ j ∧ serves L k x := by
  apply Classical.byContradiction;intro no
  have e (k) : vote L x k ≤ if k=j then 1 else 0 := by
    by_cases t : k=j
    · rw [ite_eq_left t];unfold vote;split <;> decide
    simp [vote,t,show ¬serves L k x from fun g => no ⟨_,t,g⟩]
  have a := sumI_mono e
  rw [sumI_delta] at a; unfold crowd at c;omega

private theorem mark2 (z : count L x=0) (g : serves L j x) (p : serves L k x)
    (ne : k≠j) : multiple L x = 1 := by
  have b (l) : (if l=j then 1 else 0) + (if l=k then 1 else 0) ≤ vote L x l := by
    by_cases e : l=j
    · subst l;simp [vote,g,Ne.symm ne]
    by_cases r : l=k
    · subst l;simp [vote,p,ne]
    simp [e,r]
  have a := sumI_mono b
  rw [sumI_add,sumI_delta,sumI_delta] at a
  exact ite_eq_left ⟨z,a⟩

namespace Tight
variable (f : Tight L K a i)
include f

theorem across (n : K x ≠ 0) (z : count L x=0)
    (g : serves L j x) (p : serves L k x) (u) : serves L k (put x j u) := by
  have t := f.hit n z g k
  have c : component L j k=1 := ite_eq_left (linked g p)
  simp [Contact.hits,allAt,sum4,sum3,c,vote,p] at t
  cases u with
  | none => split at t <;> grind
  | some v =>
    rcases (by omega : v=0 ∨ v=1 ∨ v=2) with rfl|rfl|rfl <;> grind

theorem noSolo : subtotal K (multiple L) ≠ 1 := by
  intro one
  obtain ⟨x,n,z,c⟩ : ∃ x, K x ≠ 0 ∧ count L x=0 ∧ 2≤crowd L x := by
    apply Classical.byContradiction;intro no
    have v (x) : K x * multiple L x = 0 := by
      by_cases n : K x=0
      · simp [n]
      simp [multiple,show ¬(count L x=0 ∧ 2 ≤ crowd L x) from fun p => no ⟨_,n,p⟩]
    rw [subtotal,funext v,census_const,Nat.zero_mul] at one;contradiction
  obtain ⟨j,g⟩ := live_at f.h z
  obtain ⟨k,ne,p⟩ := other x j c
  obtain ⟨u,e⟩ : ∃ u : Cut, u≠axis x j := by
    by_cases t : axis x j=none
    · exact ⟨some 0,by simp [t]⟩
    exact ⟨none,Ne.symm t⟩
  have b := f.across n z g p u
  obtain ⟨v,q⟩ := b.2
  have r : K (put (put x j u) k v) ≠ 0 := by
    rw [f.s.closed _ _ b,f.s.closed _ _ g];exact n
  have h : serves L j (put (put x j u) k v) := by
    rw [put_comm _ _ _ _ _ (Ne.symm ne)]
    exact keep (f.across n z p g v) u
  have t : put (put x j u) k v ≠ x := by
    intro a
    have y := congrArg (fun w => axis w j) a
    rw [axis_put_other _ _ _ _ ne,axis_put_self] at y;contradiction
  have s := HubTight.pair f.s r n t (multiple L)
  rw [mark2 q h (keep b v) ne,mark2 z g p ne,one] at s;omega

end Tight
end Ternary.Active.Refine.Foot.Offset.PrismT
