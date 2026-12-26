import Ternary.LapwingGrid

/-! Uniform obstruction to small linear or sublinear pointwise grid prices. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem sharp (n : Nat) : ∃ A : List (Box (n+1)), EvenAP A ∧
    0 < marks A ∧ marks A ≤ 2 * 3^(n+1) ∧
    4725 * ((n+1)*marks A) ≤ 16384 * (6*lines A) := by
  obtain ⟨A,h,p,q,r⟩ := main n
  refine ⟨A,h,p,q,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pop_pos n n)
  calc
    _ = 4725 * population n n * ((n+1)*marks A) := by ac_rfl
    _ ≤ 16384 * quota n n * ((n+1)*marks A) :=
      Nat.mul_le_mul_right _ (uniform n)
    _ = 16384 * (quota n n * ((n+1)*marks A)) := Nat.mul_assoc _ _ _
    _ ≤ 16384 * (population n n * (6*lines A)) := Nat.mul_le_mul_left _ r
    _ = _ := by ac_rfl

theorem barrier (n a b : Nat) (lt : 16384*a < 4725*b*(n+1)) :
    ∃ A : List (Box (n+1)), EvenAP A ∧ 0 < marks A ∧
      a*marks A < b*(6*lines A) := by
  obtain ⟨A,h,p,_,r⟩ := sharp n
  refine ⟨A,h,p,?_⟩
  have e : 16384 * (a*marks A) < 16384 * (b*(6*lines A)) := by
    calc
      _ = (16384*a)*marks A := by ac_rfl
      _ < (4725*b*(n+1))*marks A := Nat.mul_lt_mul_of_pos_right lt p
      _ = b*(4725*((n+1)*marks A)) := by ac_rfl
      _ ≤ b*(16384*(6*lines A)) := Nat.mul_le_mul_left _ r
      _ = _ := by ac_rfl
  omega

theorem failure (n : Nat) (h : 13 ≤ n) :
    ∃ A : List (Box (n+1)), EvenAP A ∧ 0 < marks A ∧
      27*marks A < 7*(6*lines A) :=
  barrier n 27 7 (by omega)

end Ternary.Lapwing
