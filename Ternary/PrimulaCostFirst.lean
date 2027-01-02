import Ternary.PrimulaFormulaReadout

/-! The first class saves one box per free binary key. -/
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
theorem first_cost (k n : Nat) : (first k n).length+2^n=2^(k+n) := by
  have h := congrArg (fun x => 2^n*x) (punctured_size k)
  change 2^n*((punctured k).length+1)=2^n*2^k at h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (2^k)] at h
  rw [first,pad_size,Nat.pow_add]
  exact h

end Ternary.PrimulaCost
