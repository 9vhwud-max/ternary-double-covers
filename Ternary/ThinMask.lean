import Ternary.JointMask

/-! Width four on a mask. Only the holes of positive weight need an
active direction. Removing one specified axis from a five-axis block
gives the second application. -/
namespace Ternary.Active.Refine.Cascade
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {K : Window d → Nat}

theorem Outer.holes_four (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (eligible : ∀ x, K x ≠ 0 → count L x = 0 → ∃ j, A j ∧ field L j x % 2 = 1)
    (stable : Outer.Stable L A K) :
    census 1 1 K ≤ subtotal K (count L) := by
  have row (x) : K x + K x * active L A x * count L x ≤
      K x * active L A x + K x * count L x := by
    by_cases a : ∃ j, A j ∧ field L j x % 2 = 1
    · simp [active,a]
    by_cases zero : K x = 0
    · simp [zero]
    have n : count L x ≠ 0 := fun z => a (eligible x zero z)
    have q := Nat.mul_le_mul_left (K x) (show 1 ≤ count L x by omega)
    simpa [active,a] using q
  have add := census_mono 1 1 row
  rw [census_add,census_add] at add
  have b := Outer.four_balance cov hw K stable
  unfold subtotal at b ⊢
  dsimp only at b
  omega

theorem thin_cost (cov : Double L) (five : size A = 5) {i : Fin d} (a : ¬ A i)
    (eligible : ∀ x, K x ≠ 0 → count L x = 0 → ∃ j, ¬ A j ∧ j ≠ i ∧ field L j x % 2 = 1)
    (stable : ∀ j, ¬ A j → j ≠ i → ∀ x, field L j x % 2 = 1 → ∀ u, K (put x j u) = K x) :
    census 1 1 K ≤ subtotal K (count L) := by
  let B := fun j => ¬ A j ∧ j ≠ i
  have hw (j) (_ : B j) : sumI (band L B j) ≤ 4 := by
    have row (k) : band L B j k + (if k=i then 1 else 0) ≤ (if ¬A k then 1 else 0) := by
      by_cases e : k=i
      · subst k; simp [band,B,a]
      by_cases ak : A k
      · simp [band,B,ak,e]
      simp [band,B,ak,e]; unfold component; split <;> omega
    have q := sumI_mono row
    rw [sumI_add,sumI_delta] at q
    unfold size at five
    omega
  apply Outer.holes_four cov hw
  · intro x m z
    obtain ⟨j,n,ne,g⟩ := eligible x m z
    exact ⟨j,⟨n,ne⟩,g⟩
  intro j x p u
  exact stable j p.1.1.1 p.1.1.2 x p.1.2.1 u

end Ternary.Active.Refine.Cascade
