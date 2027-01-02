import Ternary.PrimulaHoleCost

/-! Evaluate the punctured partition and its missing corner. -/
namespace Ternary.PrimulaCore
open Cycle Lift
set_option maxHeartbeats 23720000
set_option maxRecDepth 23726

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
theorem patch (x : Point d) : tally (punctured d) x+tally (corner d) x=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tally (punctured (d+1)) x+tally (front (.one 2) (corner d)) x=1
    rw [punctured,count_join,count_front,count_front,count_front,stock_count]
    by_cases e : x.1=2
    · simpa [Side.hit,e] using ih x.2
    simp [Side.hit,e]

end Ternary.PrimulaCore
