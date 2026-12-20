import Ternary.AdaptTickets

/-! An arbitrary deletion from each rank of size five is permitted.
The reserve test now has congestion one. -/
namespace Ternary.Active.Refine.Cascade.Adapt
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}
  {x : Window d} {i j : Fin d}

def Cut41 (L : List (Box d)) (A : Fin d → Prop) :=
  (∀ i, A i → sumI (band L A i) ≤ 4) ∧
  (∀ i, ¬A i → sumI (band L (fun j => ¬ A j) i) ≤ 1)

private theorem along (p : Path L i j) : rank L i ≤ rank L j := by
  induction p with
  | nil => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (ordered _ _ e)

theorem trim (five : Five L) {omitAt : Fin d → Fin d}
    (keep : ∀ i, rank L (omitAt i) = rank L i)
    (one : ∀ i j, rank L i = rank L j → omitAt i = omitAt j) :
    Cut41 L (fun i => sumI (component L i) ≤ 4 ∨ i ≠ omitAt i) := by
  let X (i) := sumI (component L i) ≤ 4 ∨ i ≠ omitAt i
  have eq (i j) (e : rank L i = rank L j) : component L i = component L j := by
    funext t
    have u (k) : component L k t = if rank L k = rank L t then 1 else 0 := by
      by_cases b : rank L k = rank L t
      · simp [component,b,same_component b]
      have n : ¬(Path L k t ∧ Path L t k) := fun p => b (Nat.le_antisymm (along p.1) (along p.2))
      simp [component,n,b]
    rw [u,u,e]
  constructor
  · intro i _
    by_cases small : sumI (component L i) ≤ 4
    · exact Nat.le_trans (sumI_mono (fun j => show band L X i j ≤ component L i j by
        unfold band; split <;> omega)) small
    have no : ¬ X (omitAt i) := by
      unfold X
      rw [eq _ _ (keep i),one _ _ (keep i)]
      simp [small]
    have row (j) : band L X i j + (if j=omitAt i then 1 else 0) ≤ component L i j := by
      by_cases q : j=omitAt i
      · subst j; simp [band,no,component,same_component (keep i).symm]
      simp [band,q]; split <;> omega
    have t := sumI_mono row
    rw [sumI_add,sumI_delta] at t
    have := five i
    change sumI (band L X i) ≤ 4
    omega
  intro i a
  have ii : i=omitAt i := Classical.byContradiction fun k => a (.inr k)
  have row (j) : band L (fun k => ¬ X k) i j ≤ (if j=i then 1 else 0) := by
    unfold band component
    split
    · rename_i n
      split
      · rename_i p
        have jj : j=omitAt j := Classical.byContradiction fun k => n (.inr k)
        have t := one i j (Nat.le_antisymm (along p.1) (along p.2))
        rw [show j=i from jj.trans (t.symm.trans ii.symm)]
        simp
      omega
    omega
  have t := sumI_mono row
  rw [sumI_delta] at t
  exact t

theorem cut_exists (five : Five L) : ∃ A, Cut41 L A := by
  let f (r : Nat) (p : ∃ i, rank L i = r) := Classical.choose p
  let g (i) := f (rank L i) ⟨i,rfl⟩
  have e (i) : rank L (g i) = rank L i :=
    Classical.choose_spec (show ∃ j, rank L j = rank L i from ⟨i,rfl⟩)
  have same (i j) (a : rank L i = rank L j) : g i = g j := by
    have h (r s : Nat) (p : ∃ i, rank L i = r) (q : ∃ i, rank L i = s)
        (b : r=s) : f r p = f s q := by subst s; rfl
    exact h _ _ _ _ a
  exact ⟨_,trim five e same⟩

/-- This is a packing by actual odd lines, not by Through-tiles.
It need not be constant on foreign lines. -/
theorem automatic (cov : Double L) (five : Five L) :
    ∃ A, Cut41 L A ∧ Invoice L 3 2 (load (ticket L A)) ∧
      (∀ x, load (ticket L A) x ≤ 1) ∧
      (∀ x, Y L A x = 1 → count L x = 0 → load (ticket L A) x = 1) := by
  obtain ⟨A,c⟩ := cut_exists five
  exact ⟨A,c,ticket_price cov A,congestion cov c.2,
    fun x a z => Nat.le_antisymm (congestion cov c.2 x) (meets cov a z)⟩

noncomputable def stuck (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if paid (ticket L A) (bank L A) x < 60 * need L A x then 1 else 0

noncomputable def extra (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  paid (ticket L A) (bank L A) x - 60 * need L A x

theorem obstruction (cov : Double L) (c : Cut41 L A) :
    60 * 4^d + census 1 1 (unused L A (ticket L A) (bank L A) 1) +
        census 1 1 (extra L A) ≤
    60 * (2^d * L.length) + 60 * census 1 1 (stuck L A) := by
  have h := ledger cov c.1 (M:=ticket L A) (P:=bank L A)
    (fun y => Nat.mul_le_mul_right _ (congestion cov c.2 y))
  have t (y) : extra L A y + 60 * need L A y ≤
      paid (ticket L A) (bank L A) y + 60 * stuck L A y := by
    have lo : need L A y ≤ 1 := by
      have := outside_odd (L:=L) (A:=A) y
      unfold need emptyAt; split <;> simp <;> omega
    unfold extra stuck; split <;> omega
  have b := census_mono 1 1 t
  rw [census_add,census_add,census_mul,census_mul] at b
  omega

theorem enough (cov : Double L) (c : Cut41 L A)
    (b : 60 * census 1 1 (stuck L A) ≤
      census 1 1 (unused L A (ticket L A) (bank L A) 1) + census 1 1 (extra L A)) :
    2^d ≤ L.length := by
  have := obstruction cov c
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Cascade.Adapt
