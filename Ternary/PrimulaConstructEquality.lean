import Ternary.PrimulaConstructSize

/-! The integer power estimate is attained. -/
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
theorem equality (w : 0<k) (n : Nat) :
    2^k*(2*2^(k+n))=2^k*(first k n++second k n).length+2^(k+n) := by
  have e := congrArg (fun x => 2^k*x) (PrimulaConstruct.size w n).symm
  change 2^k*(2*2^(k+n))=2^k*((first k n++second k n).length+2^n) at e
  rw [Nat.mul_add,←Nat.pow_add] at e
  exact e

end Ternary.PrimulaConstruct
