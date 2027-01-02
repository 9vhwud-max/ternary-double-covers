import Ternary.PrimulaRemoveSeparate

/-! Build the entire agreeing partition. -/
namespace Ternary.PrimulaStock
open Cycle Lift
set_option maxHeartbeats 23700000
set_option maxRecDepth 23706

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
def stock : (d : Nat) → List (Box d)
  | 0 => [()]
  | n+1 => cut 2 (stock n)

theorem clan_stock (d : Nat) : Clan Eq (stock d) := by
  induction d with
  | zero => exact PrimulaSide.unit _ _
  | succ d ih => exact agree ih

end Ternary.PrimulaStock
