import Ternary.PrimulaSolidStep

/-! Compare plain walks to the two earlier parity tallies. -/
namespace Ternary.PrimulaSingle
open Cycle Lift
set_option maxHeartbeats 23640000
set_option maxRecDepth 23646

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
open PrimulaSolid
theorem count (b : Bool) (x : Point d) :
    tally (paths d b false) x=tally (even d b) x ∧
    tally (paths d b true) x=tally (odd d b) x := by
  induction d generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [walk_step,walk_step,even_step,odd_step,Bool.not_true,Bool.not_false,
      (ih b x.2).1,(ih b x.2).2,(ih (!b) x.2).1,(ih (!b) x.2).2]
    exact ⟨rfl,rfl⟩

end Ternary.PrimulaSingle
