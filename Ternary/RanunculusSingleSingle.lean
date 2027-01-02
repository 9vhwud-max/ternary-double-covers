import Ternary.RanunculusBillBillSum

/-! A negative needs a singleton side to earn credit. -/
namespace Ternary.RanunculusSingle
open Cycle Lift
set_option maxHeartbeats 24630000
set_option maxRecDepth 24636

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
open RanunculusLine
open RanunculusSmall
open RanunculusSpread
open RanunculusCapacity
open RanunculusLoss
open RanunculusBill
def marked (b c : Side) (z : Int) :=
  if small b + small c = 0 then 0 else pos (-z)

def debt (X : List α) (s t : α → Side) (f : α → Int) :=
  total X (fun a => marked (s a) (t a) (f a))

theorem onlyNegative (X : List α) (s t : α → Side) (f : α → Int) :
    debt X s t f ≤ countPos X (fun a => -f a) := by
  apply total_le
  intro a _
  change marked (s a) (t a) (f a) ≤ pos (-f a)
  unfold marked
  split <;> omega

end Ternary.RanunculusSingle
