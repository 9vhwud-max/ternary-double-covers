import Ternary.RanunculusTermsAdd

/-! Count the successful signed tests. -/
namespace Ternary.RanunculusSigns
open Cycle Lift
set_option maxHeartbeats 24560000
set_option maxRecDepth 24566

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
def fee (b : Side) (z : Int) := (pos z + pos (-z)) * small b

theorem turns (b : Side) (z : Int) :
    tri (fun i => pos (turn b z i)) = pos z + fee b z := by
  simp only [RanunculusTurn.turn,product,triAdd,triScale,(signedTable b).1,(signedTable b).2,
    fee,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.add_assoc]

end Ternary.RanunculusSigns
