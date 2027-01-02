import Ternary.PrimulaHolePuncture

/-! Puncturing removes exactly one box. -/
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
theorem punctured_size (d : Nat) : (punctured d).length+1=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [punctured,List.length_append,len_front,len_front,stock_size,Nat.pow_succ]
    omega

end Ternary.PrimulaHole
