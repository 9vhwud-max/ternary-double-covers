import Ternary.SoraSquare

/-! Recovering directed leaves from the excess in rank two. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def Alone (L : List (Box d)) (i j : Fin d) := ∀ k, k ≠ j → Xij L i k = 0

/-- The two ends of an edge may have different needs. A rank-two support
of size three can fund a primary arrow at only one end. -/
noncomputable def credit (L : List (Box d)) (s i j : Fin d) : Nat := by
  classical
  exact if i=s then 0 else if j=s then 2*Xij L i j else
    if 6 ≤ Xij L i j ∨ (Xij L i j = 5 ∧ Alone L i j ∧ ¬ Alone L j i) then 6
    else if 4 ≤ Xij L i j ∨ (Xij L i j = 3 ∧ arrow L i j) then 4
    else if 2 ≤ Xij L i j then 2 else 0

theorem credit_cap (H : Hub L s o) (i j : Fin d) :
    credit L s i j + credit L s j i ≤ 2 * Xij L i j := by
  by_cases a : i=s
  · subst i; simp [credit,Xij_symm L j s]; split <;> omega
  by_cases c : j=s
  · subst j; simp [credit,a]
  have e : Xij L i j = 3 → arrow L i j → arrow L j i → False := by
    intro w p q
    have ij : i ≠ j := by intro z; subst j; simp [Xij] at w
    have := both_cost H.double H.noPoints ij (H.rest _ a) (H.rest _ c) p q
    omega
  unfold credit
  rw [ite_eq_right a,ite_eq_right c,ite_eq_right c,ite_eq_right a,Xij_symm L j i]
  split <;> split <;> grind

theorem credit_small (H : Hub L s o) (a : i ≠ s) (t : Xij L i j ≠ 0) :
    2 ≤ credit L s i j := by
  unfold credit
  rw [ite_eq_right a]
  by_cases c : j=s
  · rw [ite_eq_left c]; omega
  have ij : i ≠ j := by intro e; subst j; simp [Xij] at t
  have r : 2 ≤ Xij L i j := by
    by_cases u : Xij L i j = 1
    · have z (v : Z) : Y L i j v = 0 := by
        have p := Y_cap L i j ij v
        rw [H.rest _ c,u] at p
        have := Y_ne_one H.double H.noPoints i (H.rest _ a) j v; omega
      have q := Y_sum L i j ij
      rw [H.rest _ c,u,sum3,z,z,z] at q; omega
    · omega
  rw [ite_eq_right c]
  split <;> first | omega | split <;> first | omega | simp [r]

theorem credit_main (a : i ≠ s) (w : 3 ≤ Xij L i j) (p : j ≠ s → arrow L i j) :
    4 ≤ credit L s i j := by
  unfold credit
  rw [ite_eq_right a]; split
  · omega
  · next e =>
      have := p e
      split <;> grind

theorem credit_or_leaf (a : i ≠ s) (ij : i ≠ j) (w : 3 ≤ Xij L i j)
    (z : Alone L i j) : 6 ≤ credit L s i j ∨ Block L s i j := by
  by_cases c : j=s
  · left; unfold credit; rw [ite_eq_right a,ite_eq_left c]; omega
  by_cases e : 6 ≤ Xij L i j ∨ (Xij L i j = 5 ∧ Alone L i j ∧ ¬ Alone L j i)
  · left; unfold credit; rw [ite_eq_right a,ite_eq_right c,ite_eq_left e]; omega
  right
  refine ⟨a,c,ij,w,by omega,z,?_⟩
  intro q
  exact Classical.byContradiction (fun r => e (.inr ⟨q,z,r⟩))

theorem credit_row (H : Hub L s o) (i : Fin d) :
    6 ≤ sumI (credit L s i) + 2 * marked L s i + 6 * (if i=s then 1 else 0) := by
  by_cases a : i=s
  · rw [ite_eq_left a]; omega
  obtain ⟨j,ij,w,p⟩ := target H.double H.noPoints H.center H.rest i a
  have u := credit_main a w p
  have v := sumI_ge (credit L s i) j
  by_cases r : ∃ k, k ≠ j ∧ Xij L i k ≠ 0
  · obtain ⟨k,hk,q⟩ := r
    have := sum_two_le (credit L s i) hk
    have := credit_small H a q; omega
  · have z : Alone L i j := fun k hk =>
      Classical.byContradiction (fun e => r ⟨k,hk,e⟩)
    rcases credit_or_leaf a ij w z with h|P
    · omega
    · rw [marked_eq P]; omega

theorem credit_total (H : Hub L s o) :
    sumI (fun i => sumI (credit L s i)) ≤ 2 * C L 2 := by
  have t := sumI_mono (fun i => sumI_mono (credit_cap H i))
  simp only [sumI_add,sumI_mul,← transpose (credit L s),sum_Xij] at t
  omega

/-- Each unit above minimum rank-two cost can lose at most one directed leaf. -/
theorem leaves (H : Hub L s o) : 3*(d-1) ≤ marks L s + C L 2 := by
  have t := sumI_mono (fun i => credit_row H i)
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_delta] at t
  have r : sumI (fun _ : Fin d => 6) = 6*d := by
    have p := sumI_mul 6 (fun _ : Fin d => 1)
    simpa only [Nat.mul_one,one_count] using p
  rw [r] at t
  have := credit_total H
  unfold marks; omega

end Ternary.Sora
