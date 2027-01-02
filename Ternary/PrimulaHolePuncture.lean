import Ternary.PrimulaStockComplete

/-! Remove the all-special corner. -/
namespace Ternary.PrimulaHole
open Cycle Lift
set_option maxHeartbeats 23710000
set_option maxRecDepth 23716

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
def punctured : (d : Nat) → List (Box d)
  | 0 => []
  | n+1 => front (.one 2) (punctured n) ++ front (.omitOne 2) (stock n)

theorem clan_punctured (d : Nat) : Clan Eq (punctured d) := by
  induction d with
  | zero => exact PrimulaSide.unit _ _
  | succ d ih =>
    exact PrimulaSide.join (PrimulaSide.lift walls.1 ih)
      (PrimulaSide.lift walls.2 (clan_stock _))

end Ternary.PrimulaHole
