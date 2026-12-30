import Ternary.XenicusVacancy

/-! A minimum square loses its entire full rank. -/
namespace Ternary.Xenicus
open Lower Chart
set_option maxHeartbeats 5560000
set_option maxRecDepth 5566

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}

theorem two_fixed {L : List (Box 2)} (h : StarLit L) (m : L.length=5) :
    C L 1=5 ∧ C L 2=0 := by
  have f := rigid_two L h m
  have a : C L 1=total L (fun _ => 1) :=
    Nat.le_antisymm (total_le _ _ _ (by intro x u; rw [f x u]; decide))
      (total_le _ _ _ (by intro x u; rw [f x u]; decide))
  have b : C L 2≤total L (fun _ => 0) :=
    total_le _ _ _ (by intro x u; rw [f x u]; decide)
  rw [total_const] at a b
  omega

theorem square_trade {L : List (Box 2)} (h : StarLit L) :
    6≤L.length ∨ (L.length=5 ∧ C L 1=5 ∧ C L 2=0) := by
  have u := two h
  by_cases m : L.length=5
  · exact Or.inr ⟨m,two_fixed h m⟩
  exact Or.inl (by omega)

end Ternary.Xenicus
