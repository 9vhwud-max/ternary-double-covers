import Ternary.SoraTotals

/-! Summing the common account; a quadratic charge for all isolated blocks. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

noncomputable def gap (L : List (Box d)) (s i k : Fin d) : Nat := by
  classical
  exact if Gap L s i k then 1 else 0

noncomputable def gaps (L : List (Box d)) (s : Fin d) :=
  sumI fun i => sumI (gap L s i)

theorem paid_total (H : Hub L s o) : gaps L s ≤ sumT (ticket L s o) := by
  have r (i k : Fin d) :
      2*gap L s i k ≤ receipts L s o i k + receipts L s o k i := by
    unfold gap
    split
    · next h => exact h.funded H
    · omega
  have t := sumI_mono (fun i => sumI_mono (r i))
  simp only [sumI_add,sumI_mul] at t
  have h : sumI (fun i => sumI (fun k => receipts L s o i k)) =
      sumT (ticket L s o) := (turnT (ticket L s o)).symm
  have z : sumI (fun i => sumI (fun k => receipts L s o k i)) =
      sumT (ticket L s o) := (transpose (receipts L s o)).symm.trans h
  change 2*gaps L s ≤ sumI (fun i => sumI (fun k => receipts L s o i k)) +
    sumI (fun i => sumI (fun k => receipts L s o k i)) at t
  rw [h,z] at t; omega

/-- One extra unit per exceptional unordered support. We count ordered
triples throughout, so there is no division or rounding in this statement. -/
theorem gap_budget (H : Hub L s o) :
    6*gaps L s ≤ 6*C L 3 + sumT (extra L) ∧ 5*sumT (extra L) ≤ 6*C L 3 := by
  have u := monoT (F := Six (ticket L s o))
    (G := fun i j k => size3 L i j k + extra L i j k) (cap_ticket H)
  have z := monoT (F := fun i j k => 5 * extra L i j k) (G := size3 L) (extra_cost L)
  have a : sumT (fun i j k => size3 L i j k + extra L i j k) =
      sumT (size3 L) + sumT (extra L) := by simp only [sumT,sumI_add]
  have b : sumT (fun i j k => 5*extra L i j k) = 5*sumT (extra L) := by
    simp only [sumT,sumI_mul]
  rw [six_total,a,size_total] at u
  rw [b,size_total] at z
  have := paid_total H; omega

theorem gap_bound (H : Hub L s o) : 5*gaps L s ≤ 6*C L 3 := by
  have := gap_budget H; omega

noncomputable def marked (L : List (Box d)) (s i : Fin d) : Nat := by
  classical
  exact if ∃ j, Block L s i j then 1 else 0

noncomputable def marks (L : List (Box d)) (s : Fin d) := sumI (marked L s)

noncomputable def free (L : List (Box d)) (s : Fin d) : Nat := by
  classical
  exact if ∀ i, Xij L s i = 0 then 1 else 0

theorem marked_self (L : List (Box d)) (s : Fin d) : marked L s s = 0 := by
  unfold marked; rw [ite_eq_right (fun e => e.elim fun _ h => h.left rfl)]

theorem marked_eq (P : Block L s i j) : marked L s i = 1 := by
  unfold marked; rw [ite_eq_left ⟨j,P⟩]

theorem marked_exists (h : marked L s i ≠ 0) : ∃ j, Block L s i j := by
  unfold marked at h
  split at h
  · assumption
  · contradiction

theorem free_eq (h : ∀ i, Xij L s i = 0) : free L s = 1 := by
  unfold free; rw [ite_eq_left h]

theorem free_of_ne (h : free L s ≠ 0) : ∀ i, Xij L s i = 0 := by
  unfold free at h; split at h
  · assumption
  · contradiction

theorem unmarked {i : Fin d} (h : i ≠ s) (a : marked L s i = 0) :
    ¬ Eligible L s i := by
  rintro (⟨e,_⟩|⟨j,P⟩)
  · exact h e
  · rw [marked_eq P] at a; contradiction

theorem gap_center (L : List (Box d)) (s k : Fin d) :
    gap L s s k = free L s * marked L s k := by
  unfold gap
  split
  · next e =>
      have x := e.2.2.1
      rcases e.1 with ⟨_,h⟩|⟨j,P⟩
      · rcases e.2.1 with ⟨u,_⟩|⟨j,Q⟩
        · exact (x u.symm).elim
        · rw [free_eq h,marked_eq Q]
      · exact (P.left rfl).elim
  · next e =>
      by_cases a : free L s = 0
      · simp [a]
      by_cases b : marked L s k = 0
      · simp [b]
      obtain ⟨j,Q⟩ := marked_exists b
      have := free_of_ne a
      exact (e ⟨.inl ⟨rfl,this⟩,.inr ⟨j,Q⟩,Q.left.symm,this k⟩).elim

end Ternary.Sora
