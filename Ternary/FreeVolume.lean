import Ternary.FreeHub

/-! At half price if a pair has no second compatible placement along
some common coordinate. Factor 16 is sharp for the width calculation. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}

def Flexible (L : List (Box d)) (p : Pair d) :=
  ∀ j, axis p.1 j = axis p.2 j → ∃ x u v, u ≠ v ∧
    Seen L p (put x j u) ∧ Seen L p (put x j v)

def limit (p : Pair d) := dist p.1 p.2 - 3

noncomputable def row (L : List (Box d)) (p : Pair d) (x : Window d) :=
  if Seen L p x then width L x p - 3 else 0

noncomputable def volume (L : List (Box d)) (p : Pair d) := census 1 1 (row L p)

theorem actual (L : List (Box d)) (x : Window d) (p : Pair d) :
    billAt L x p = row L p x := by
  unfold billAt row Seen
  split <;> (try split) <;> first | omega | grind

theorem bound (L : List (Box d)) (p : Pair d) :
    volume L p ≤ limit p * 2^(d-dist p.1 p.2) := by
  have r (x) : row L p x ≤ limit p * (oddHit x p.1 * oddHit x p.2) := by
    unfold row; split
    · rename_i t
      obtain ⟨a,b⟩ := first_mem t.1
      rw [(Foot.Offset.Carrier.marked.mp a).2,(Foot.Offset.Carrier.marked.mp b).2,Nat.mul_one]
      exact Nat.sub_le_sub_right (widths L x p).2 3
    exact Nat.zero_le _
  have h := census_mono 1 1 r; rw [census_mul] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (overlap_size p.1 p.2).2)

private theorem one (f : Cut → Nat) (r : Nat)
    (bound : ∀ u, f u ≤ r) (uniq : ∀ u v, u ≠ v → f u = 0 ∨ f v = 0) :
    sum4 f ≤ r := by
  have := uniq none (some 0) (by decide)
  have := uniq none (some 1) (by decide)
  have := uniq none (some 2) (by decide)
  have := uniq (some 0) (some 1) (by decide)
  have := uniq (some 0) (some 2) (by decide)
  have := uniq (some 1) (some 2) (by decide)
  have := bound none; have := bound (some 0); have := bound (some 1); have := bound (some 2)
  simp only [sum4,sum3]; omega

theorem twin_line (j : Fin d)
    (a : axis p.1 j = axis p.2 j) (x : Window d)
    (no : ∀ u v, u ≠ v → ¬ (Seen L p (put x j u) ∧ Seen L p (put x j v))) :
    2 * allAt j (row L p) x ≤ limit p * allAt j (jointHit p) x := by
  have h : allAt j (row L p) x ≤ limit p := by
    apply one
    · intro u; unfold row; split
      · exact Nat.sub_le_sub_right (widths L _ p).2 3
      exact Nat.zero_le _
    intro u v n; have := no u v n
    by_cases q : Seen L p (put x j u)
    · exact Or.inr (ite_eq_right fun z => this ⟨q,z⟩)
    exact Or.inl (ite_eq_right q)
  by_cases b : ∃ u, Seen L p (put x j u)
  · obtain ⟨u,g⟩ := b
    have tr (t : Box d) (m : t ∈ atPoint L (put x j u)) :
        ∀ v, oddHit (put x j v) t = edge (axis t j) v := by
      obtain ⟨m,q⟩ := Foot.Offset.Carrier.marked.mp m
      exact in_line (List.mem_filter.mp (carried m q)).2
    have b := tr p.1 (first_mem g.1).1
    have c := tr p.2 (first_mem g.1).2
    have two : allAt j (jointHit p) x = 2 := by
      simp only [allAt,jointHit,b,c,a]
      generalize axis p.2 j = s
      cases s <;> rename_i u <;> revert u <;> decide
    rw [two]; omega
  have z (u) : row L p (put x j u) = 0 := ite_eq_right fun h => b ⟨u,h⟩
  simp [allAt,sum4,sum3,z]

theorem half (no : ¬Flexible L p) :
    2 * volume L p ≤ limit p * 2^(d-dist p.1 p.2) := by
  obtain ⟨j,a,t⟩ : ∃ j, axis p.1 j = axis p.2 j ∧
      ∀ x u v, u ≠ v → ¬(Seen L p (put x j u) ∧ Seen L p (put x j v)) := by
    apply Classical.byContradiction; intro neg
    apply no; intro j e; apply Classical.byContradiction; intro fail
    exact neg ⟨j,e,fun x u v n q => fail ⟨x,u,v,n,q⟩⟩
  have m := census_mono 1 1 (fun x => twin_line j a x (t x))
  rw [census_mul,census_mul,average,average,Nat.mul_left_comm (limit p) 4] at m
  have g : census 1 1 (jointHit p) ≤ 2^(d-dist p.1 p.2) := (overlap_size p.1 p.2).2
  have := Nat.mul_le_mul_left (limit p) g
  unfold volume; omega

private theorem units (k : Nat) : 16*(k-3) ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : 4 ≤ k
    · rw [Nat.pow_succ]; omega
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem capacity (L : List (Box d)) (p : Pair d) :
    16 * volume L p ≤ 2^d ∧ (¬Flexible L p → 32 * volume L p ≤ 2^d) := by
  have a := Nat.mul_le_mul_right (2^(d-dist p.1 p.2)) (units (dist p.1 p.2))
  rw [←Nat.pow_add,Nat.add_sub_of_le (overlap_size p.1 p.2).1,Nat.mul_assoc] at a
  change 16 * (limit p * 2^(d-dist p.1 p.2)) ≤ 2^d at a
  have := bound L p
  constructor
  · omega
  intro n; have := half n; omega

end Ternary.Active.Refine.Foot.Offset.Free
