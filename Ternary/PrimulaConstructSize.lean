import Ternary.PrimulaCostSecond

/-! Count the two classes together. -/
namespace Ternary.PrimulaConstruct
open Cycle Lift
set_option maxHeartbeats 23790000
set_option maxRecDepth 23796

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
open PrimulaTaller
open PrimulaPad
open PrimulaFormula
open PrimulaCost
theorem size (w : 0<k) (n : Nat) :
    (first k n++second k n).length+2^n=2*2^(k+n) := by
  rw [List.length_append,second_cost w]
  have t := first_cost k n
  omega

end Ternary.PrimulaConstruct
