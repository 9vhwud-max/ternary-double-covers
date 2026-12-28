import Ternary.KokakoEquality
import Ternary.ThornResult

/-! Exclude the smallest expanded double cover at cost thirty-three. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem at_floor (h : Mixed A U) (n : A.length+U.length=33) :
    A.length≤24 := by
  have q := Ternary.five_exact.2 _ (expand h)
  simp only [List.length_append] at q
  apply Nat.le_of_not_gt
  intro e
  have l := Thorn.minimum_ranks (expand h) (by simp only [List.length_append]; omega)
  simp only [Hillstar.add] at l
  by_cases m : C U 5=0
  · have := (low h n m).2.1
    omega
  · have := separate h m
    have := minus h
    omega

theorem bound (h : Mixed A U) :
    24*32 + A.length ≤ 24*(A.length+U.length) := by
  have a := tight h
  have b := at_floor h
  omega

theorem attained5 :
    ∃ A U : List (Box 5), Mixed A U ∧ A.length=10 ∧ A.length+U.length=33 :=
  Hillstar.attained 5 (by decide)

theorem best_range (q : Nat)
    (all : ∀ A U : List (Box 5), Mixed A U →
      q*32+A.length≤q*(A.length+U.length)) : 10≤q := by
  obtain ⟨A,U,v,i,j⟩ := attained5
  have := all A U v
  rw [j,i] at this
  omega

end Ternary.Kokako
