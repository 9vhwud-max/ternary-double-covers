import Ternary.TautBudget

namespace Ternary.Active.Refine.Foot.Offset.Free.Taut
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

open Joint Dual
variable {R : List (Box 9)} {D : List (Pair 9)} {p : Pair 9}

theorem full (l : 30 ≤ Free.volume R p) (v : dist p.1 p.2 = 4 ∨ dist p.1 p.2 = 5) :
    ∃ x, Seen R p x ∧ width R x p = dist p.1 p.2 := by
  apply Classical.byContradiction;intro no
  have a (x) : Free.row R p x ≤
      (dist p.1 p.2 - 4) * (oddHit x p.1 * oddHit x p.2) := by
    unfold Free.row;split
    · rename_i s
      obtain ⟨b,c⟩ := first_mem s.1
      rw [(Carrier.marked.mp b).2,(Carrier.marked.mp c).2,Nat.mul_one]
      have := (widths R x p).2
      have z : width R x p ≠ dist p.1 p.2 := fun e => no ⟨x,s,e⟩
      omega
    exact Nat.zero_le _
  have k := census_mono 1 1 a
  rw [census_mul] at k
  have t := Nat.le_trans k
    (Nat.mul_le_mul_left (dist p.1 p.2 - 4) (overlap_size p.1 p.2).2)
  unfold Free.volume at l
  rcases v with v|v <;> rw [v] at t <;> omega

theorem together {x : Window 9} (cov : Double R) (s : Seen R p x)
    (v : width R x p = dist p.1 p.2) (i : Fin 9) (n : axis p.1 i ≠ axis p.2 i) :
    Common R i x p.1 p.2 := by
  apply (co_support cov s.1 (i:=i) _).2
  intro z
  have h (j : Fin 9) : share R x p j + (if j=i then 1 else 0) ≤
      if axis p.1 j = axis p.2 j then 0 else 1 := by
    by_cases e : j=i
    · subst j;simp [z,n]
    by_cases a : axis p.1 j = axis p.2 j <;> simp [e,share,a,bit] <;> split <;> omega
  have := sumI_mono h
  rw [sumI_add,sumI_delta] at this
  unfold width dist at v;omega

theorem mask (cov : Double R) (bad : R.length < 512) (idx : Cross.Exact R D)
    (few : D.length ≤ 199) (m : p ∈ D) :
    5 ≤ pairs p.1 ∧ pairs p.1 = pairs p.2 ∧
    (∀ i, isPair (axis p.1 i) = isPair (axis p.2 i)) ∧
    ∃ x, Seen R p x ∧ ∀ i, axis p.1 i ≠ axis p.2 i → Common R i x p.1 p.2 := by
  obtain ⟨l,v⟩ := each cov bad (fun q => (idx.2.1 q).mpr) few m
  obtain ⟨x,s,w⟩ := full l v
  have c := together cov s w
  have f (i) : isPair (axis p.1 i) = isPair (axis p.2 i) := by
    by_cases a : axis p.1 i = axis p.2 i
    · rw [a]
    rw [(c i a).1,(c i a).2.1]
  have eq : pairs p.1 = pairs p.2 := by
    rw [←sumI_pairs,←sumI_pairs,funext f]
  have := (Cross.worth cov ((idx.2.1 p).mp m)).1
  exact ⟨by omega,eq,f,x,s,c⟩

end Ternary.Active.Refine.Foot.Offset.Free.Taut
