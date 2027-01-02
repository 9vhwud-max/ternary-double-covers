import Ternary.RanunculusTermsTerms

/-! Sum the products over the three letters. -/
namespace Ternary.RanunculusTerms
open Cycle Lift
set_option maxHeartbeats 24550000
set_option maxRecDepth 24556

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
theorem triAdd (g h : Fin 3 → Nat) :
    tri (fun i => g i + h i) = tri g + tri h := by simp only [tri]; omega

theorem triScale (c : Nat) (g : Fin 3 → Nat) :
    tri (fun i => c * g i) = c * tri g := by
  simp only [tri,Nat.mul_add]

end Ternary.RanunculusTerms
