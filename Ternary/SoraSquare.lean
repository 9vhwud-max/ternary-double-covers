import Ternary.SoraLedger

/-! The quadratic rank-three obstruction, with a stability parameter. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

noncomputable def paired (L : List (Box d)) (s i : Fin d) : Nat := by
  classical
  exact if ∃ j, Block L s i j ∧ marked L s j = 1 then 1 else 0

theorem paired_le (L : List (Box d)) (s i : Fin d) : paired L s i ≤ marked L s i := by
  unfold paired; split
  · next t =>
      obtain ⟨j,P,_⟩ := t
      rw [marked_eq P]; omega
  · omega

theorem paired_zero (a : marked L s i = 0) : paired L s i = 0 := by
  have := paired_le L s i; omega

theorem Block.paired_eq (P : Block L s i j) : paired L s i = marked L s j := by
  unfold paired
  split
  · next e =>
      obtain ⟨k,Q,h⟩ := e
      rw [P.unique Q,h]
  · next e =>
      by_cases a : marked L s j = 0
      · exact a.symm
      · obtain ⟨l,Q⟩ := marked_exists a; exact (e ⟨j,P,marked_eq Q⟩).elim

theorem Block.gap_eq (P : Block L s i j) (k : Fin d) :
    gap L s i k + (if k=i then 1 else 0) + marked L s j * (if k=j then 1 else 0) =
    marked L s k + free L s * (if k=s then 1 else 0) := by
  by_cases a : k=i
  · subst k
    have r : ¬ Gap L s i i := fun r => r.2.2.1 rfl
    simp [gap,r,P.ne,P.left,marked_eq P]
  by_cases b : k=j
  · subst k
    have r : ¬ Gap L s i j := fun r => by have := P.size; have := r.2.2.2; omega
    simp [gap,r,a,P.right]
  rw [ite_eq_right a,ite_eq_right b,Nat.mul_zero,Nat.add_zero]
  by_cases c : k=s
  · subst k
    rw [marked_self,ite_eq_left rfl,Nat.mul_one,Nat.zero_add]
    have u : Gap L s i s ↔ ∀ l, Xij L s l = 0 := by
      constructor
      · intro r
        rcases r.2.1 with ⟨_,t⟩|⟨l,q⟩
        · exact t
        · exact (q.left rfl).elim
      · exact fun h => ⟨.inr ⟨j,P⟩,.inl ⟨rfl,h⟩,P.left,P.sep⟩
    simp only [gap,free,u]
  · rw [ite_eq_right c,Nat.mul_zero,Nat.add_zero]
    by_cases t : marked L s k = 0
    · have u : ¬ Gap L s i k := fun g => unmarked c t g.2.1
      unfold gap; rw [ite_eq_right u,t]
    · obtain ⟨l,Q⟩ := marked_exists t
      have u : Gap L s i k := ⟨.inr ⟨j,P⟩,.inr ⟨l,Q⟩,Ne.symm a,P.out k b⟩
      unfold gap; rw [ite_eq_left u,marked_eq Q]

theorem Block.gap_row (P : Block L s i j) :
    sumI (gap L s i) + 1 + marked L s j = marks L s + free L s := by
  have e := congrArg sumI (funext P.gap_eq)
  rw [sumI_add,sumI_add,sumI_delta,sumI_mul,sumI_delta,sumI_add,sumI_mul,sumI_delta] at e
  unfold marks; omega

theorem gap_row (L : List (Box d)) (s i : Fin d) :
    sumI (gap L s i) + marked L s i + paired L s i =
    (marks L s + free L s) * marked L s i +
      (free L s * marks L s) * (if i=s then 1 else 0) := by
  by_cases e : i=s
  · subst i
    simp only [paired_zero (marked_self L s),marked_self,ite_true,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    have r := funext (gap_center L s)
    rw [r,sumI_mul]; rfl
  rw [ite_eq_right e,Nat.mul_zero,Nat.add_zero]
  by_cases a : marked L s i = 0
  · have r : gap L s i = fun _ => 0 := by
      funext k; unfold gap; rw [ite_eq_right (fun g => unmarked e a g.1)]
    rw [r,sumI_zero,a,paired_zero a,Nat.mul_zero]
  · obtain ⟨j,P⟩ := marked_exists a
    rw [marked_eq P,Nat.mul_one,P.paired_eq,P.gap_row]

theorem gap_formula (L : List (Box d)) (s : Fin d) :
    gaps L s + marks L s + sumI (paired L s) = marks L s * marks L s + 2 * (free L s * marks L s) := by
  have e := congrArg sumI (funext (gap_row L s))
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_delta,Nat.mul_one,Nat.add_mul] at e
  unfold marks at e
  unfold gaps marks; omega

/-- The directed leaves need not be matched to each other. The possible
loss of the centre costs exactly two directed edges per marked axis. -/
theorem stable_bound (H : Hub L s o) :
    5 * (marks L s * marks L s + 2 * (free L s * marks L s)) ≤
      6 * C L 3 + 5 * (marks L s + sumI (paired L s)) := by
  have := gap_formula L s; have := gap_bound H; omega

theorem one_count (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,ih]; omega

theorem match_block (M : Matching L s f) (i : Fin d) (a : i ≠ s) :
    Block L s i (f i) := by
  have z : f i ≠ s := by
    intro e
    have := M.1 i
    rw [e,(M.2.1 s).mpr rfl] at this; exact a this.symm
  have r : i ≠ f i := fun e => a ((M.2.1 i).mp e.symm)
  refine ⟨a,z,r,?_,?_,?_,?_⟩
  · rw [M.2.2]; simp [a]
  · rw [M.2.2]; simp [a]
  · intro k h; rw [M.2.2]; simp [h]
  · intro e; rw [M.2.2] at e; simp [a] at e

theorem match_marks (M : Matching L s f) : marks L s = d-1 ∧ free L s = 1 := by
  have e : (fun i => marked L s i + (if i=s then 1 else 0)) = fun _ => 1 := by
    funext i; by_cases a : i=s
    · simp [a,marked_self]
    · simp [a,marked_eq (match_block M i a)]
  have t := congrArg sumI e
  rw [sumI_add,sumI_delta,one_count] at t
  constructor
  · unfold marks; omega
  · exact free_eq (fun i => by rw [M.2.2]; simp)

theorem match_count (M : Matching L s f) : gaps L s = (d-1)^2 := by
  have t := gap_formula L s
  have e : paired L s = marked L s := by
    funext i; by_cases a : i=s
    · subst i; rw [paired_zero (marked_self L s),marked_self]
    · have p := match_block M i a
      rw [p.paired_eq,marked_eq p,marked_eq (match_block M _ p.right)]
  rw [e] at t
  change gaps L s + marks L s + marks L s = _ at t
  rw [(match_marks M).1,(match_marks M).2,Nat.one_mul] at t
  rw [Nat.pow_two]; omega

theorem matched_exception (H : Hub L s o) (M : Matching L s f) :
    6*(d-1)^2 ≤ 6*C L 3 + sumT (extra L) ∧ 5 * sumT (extra L) ≤ 6 * C L 3 := by
  rw [← match_count M]; exact gap_budget H

/-- Rank-one cost three and minimum rank-two cost force quadratic rank-three cost. -/
theorem quadratic (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 2*(d-1)) : 5*(d-1)^2 ≤ 6*C L 3 := by
  obtain ⟨s,u,t,f,M⟩ := matching h a b c
  obtain ⟨o,H⟩ := getHub h a b u t
  have := matched_exception H M; omega

end Ternary.Sora
