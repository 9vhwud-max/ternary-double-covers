import Ternary.PrimulaGuardKeep

/-! Opposite choices of cuts preserve an exact double cover. -/
namespace Ternary.PrimulaGuard
open Cycle Lift
set_option maxHeartbeats 23740000
set_option maxRecDepth 23746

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
theorem exact_pad (h : Double (L++M)) (n : Nat) :
    Double (pad 2 L n++pad 0 M n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [count_join,step,step,count_cut,count_cut,←count_join]
    exact ih _

end Ternary.PrimulaGuard
