import Ternary.PrimulaTallerLow

/-! Passing through independent factors preserves shallow coverage. -/
namespace Ternary.PrimulaTaller
open Cycle Lift
set_option maxHeartbeats 23750000
set_option maxRecDepth 23756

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
open PrimulaSingle
open PrimulaPaths
open PrimulaCircuit
open PrimulaRing
open PrimulaCut
open PrimulaRemove
open PrimulaStock
open PrimulaHole
open PrimulaCore
open PrimulaAdd
open PrimulaGuard
theorem preserve (w : ∀ x, depth x<k → 0<tally L x) (n : Nat) :
    ∀ x, depth x<k → 0<tally (pad 2 L n) x := by
  induction n with
  | zero => exact w
  | succ n ih =>
    intro x v
    rw [step,count_cut]
    rw [depth] at v
    exact ih _ (by omega)

end Ternary.PrimulaTaller
