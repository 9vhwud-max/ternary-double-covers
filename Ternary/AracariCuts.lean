import Ternary.BramblingSeventeen

/-! An exact sum of mixed prices enforces equality on every section. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
open Hazel (sumCuts)
variable {d : Nat} {A U : List (Box (d+1))}

theorem attain (h : Mixed A U) (f g : List (Box d) → Nat) (k : Nat)
    (p : ∀ S M, Mixed S M → k ≤ f S + g M)
    (q : sumCuts f A + sumCuts g U = 3*(d+1)*k) (i : Fin (d+1)) (v : Fin 3) :
    f (restrictList A i v) + g (restrictList U i v) = k := by
  let F := fun j => sum3 (fun w => f (restrictList A j w)) +
    sum3 (fun w => g (restrictList U j w))
  have z (j) : 3*k ≤ F j := by
    have := p _ _ (letter h j 0)
    have := p _ _ (letter h j 1)
    have := p _ _ (letter h j 2)
    simp only [F,sum3]; omega
  have t : sumI F ≤ 3*k*(d+1) := by
    unfold F
    rw [sumI_add,Nat.mul_right_comm]
    exact Nat.le_of_eq q
  have w := Woodhen.constant_at z t i
  have := p _ _ (letter h i 0)
  have := p _ _ (letter h i 1)
  have := p _ _ (letter h i 2)
  simp only [F,sum3] at w
  have r : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  rcases r with rfl|rfl|rfl <;> omega

theorem section_cap (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (k : Nat) :
    C (restrictList L i v) k ≤ C L k + C L (k+1) := by
  rw [C,restrict_total,C,C,← total_plus]
  apply total_le
  intro b _
  rw [pairs_shrink b i]
  have g := Woodhen.side_le (axis b i) v
  by_cases q : pairs (shrink b i)=k
  · simp only [q,ite_true,Nat.mul_one]
    have ht : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by cases axis b i <;> simp [isPair]
    rcases ht with u|u <;> simp only [u,Nat.add_zero,ite_true] <;> omega
  · simp [q]

end Ternary.Aracari
