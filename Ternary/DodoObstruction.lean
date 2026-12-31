import Ternary.DodoRows

/-! Four saturated profile orbits cannot coexist. -/
namespace Ternary.Dodo
open Cycle Lift
set_option maxHeartbeats 6670000
set_option maxRecDepth 6676

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing
variable {d : Nat} {L : List Tile}

def Saturated (A B C : Row) :=
  A 0 + B 1 + C 2 = 2 ∧ A 0 + C 1 + B 2 = 2 ∧
  B 0 + A 1 + C 2 = 2 ∧ B 0 + C 1 + A 2 = 2 ∧
  C 0 + A 1 + B 2 = 2 ∧ C 0 + B 1 + A 2 = 2

def MixedRow (A : Row) := ¬ (A 0=A 1 ∧ A 0=A 2)

theorem force_mix {A B C : Row} (a : Binary A) (b : Binary B) (c : Binary C)
    (u : Saturated A A B) (w : Saturated B B C) : MixedRow A := by
  unfold Saturated at u w
  unfold Binary at a b c
  unfold MixedRow
  omega

theorem transfer {A B C : Row} (a : Binary A) (b : Binary B)
    (m : MixedRow A) (u : Saturated A B C) : B=A := by
  unfold Binary at a b
  unfold Saturated at u
  unfold MixedRow at m
  funext i
  rcases hues i with rfl|rfl|rfl <;> omega

theorem root_two {A B : Row} (a : Binary A) (b : Binary B)
    (m : MixedRow A) (u : Saturated A A B) : tri A = 2 := by
  have t : Saturated A B A := by unfold Saturated at *; omega
  have v := transfer a b m t
  subst B
  exact u.1

theorem obstruction {A B C H J E F : Row}
    (a : Binary A) (b : Binary B) (c : Binary C) (p : Binary H) (q : Binary J)
    (z : Opposed H J) (u : Saturated A A B) (w : Saturated B B C)
    (e : Saturated A H E) (f : Saturated A J F) : False := by
  have m := force_mix a b c u w
  have k := root_two a b m u
  rw [transfer a p m e,transfer a q m f] at z
  exact Nat.lt_irrefl _ (k ▸ no_repeat A z : (2:Nat) < 2)

end Ternary.Dodo
