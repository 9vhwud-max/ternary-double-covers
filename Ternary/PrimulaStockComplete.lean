import Ternary.PrimulaStockFull

/-! A dyadic number of boxes covers every point once. -/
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
theorem stock_size (d : Nat) : (stock d).length=2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [stock,double_size,ih,Nat.pow_succ,Nat.mul_comm]

theorem stock_count (x : Point d) : tally (stock d) x=1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [stock,count_cut,ih]

end Ternary.PrimulaStock
