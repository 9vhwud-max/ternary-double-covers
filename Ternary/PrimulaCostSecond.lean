import Ternary.PrimulaCostFirst

/-! The second class always has the middle size for a positive cycle. -/
namespace Ternary.PrimulaCost
open Cycle Lift
set_option maxHeartbeats 23780000
set_option maxRecDepth 23786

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
theorem second_cost (w : 0<k) (n : Nat) : (second k n).length=2^(k+n) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [second,pad_size,number,Nat.pow_add 2 (k+1) n,Nat.mul_comm]

end Ternary.PrimulaCost
