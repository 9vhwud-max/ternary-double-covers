import Ternary.OuterFive

/-! A localized width-five estimate. K is a nonnegative integer
weight; closure is required only on productive exterior lines. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x : Window d}

theorem off_holes (z : count L x ≠ 0) : tax L A x = 0 := by
  have no (i) : loss L A x i = 0 :=
    Classical.byContradiction fun h => z (incurred h).2
  rw [tax,funext no,sumI_zero]

theorem adjusted (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (eligible : count L x = 0 → ∃ i, A i ∧ field L i x % 2 = 1) :
    50 + 60 * (active L A x * count L x) + tax L A x ≤
      55 * count L x + 60 * active L A x + bonus L A x := by
  by_cases z : count L x = 0
  · have a : active L A x = 1 := ite_eq_left (eligible z)
    have t := tax_bound cov hw x
    have h : danger L A x ≤ 1 := by unfold danger; split <;> decide
    rw [a,z]; omega
  rw [off_holes z]
  by_cases a : active L A x = 1
  · rw [a,Nat.one_mul]
    have e : count L x % 4 + 2 * carry L x = 2 := carry_formula cov _
    by_cases h : 4 ≤ count L x
    · have := heavy_bonus a h; omega
    omega
  have e : active L A x = 0 := by have := outside_odd (L:=L) (A:=A) x; omega
  rw [e,Nat.zero_mul]; omega

theorem local_five (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat)
    (holes : ∀ x, K x ≠ 0 → count L x = 0 → ∃ i, A i ∧ field L i x % 2 = 1)
    (stable : Stable L A K) :
    10 * census 1 1 K ≤ 11 * subtotal K (count L) := by
  have p (x) : 50 * K x + 60 * (K x * active L A x * count L x) + K x * tax L A x ≤
      55 * (K x * count L x) + 60 * (K x * active L A x) + K x * bonus L A x := by
    by_cases z : K x = 0
    · simp [z]
    have e := Nat.mul_le_mul_left (K x) (adjusted cov hw (holes x z))
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e
  have b := census_mono 1 1 p
  simp only [census_add,census_mul] at b
  have e := balance cov hw K stable
  simp only [subtotal] at e ⊢
  omega

end Ternary.Active.Refine.Cascade.Outer
