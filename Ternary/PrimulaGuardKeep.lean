import Ternary.PrimulaAddCost

/-! Both relations hold in the padded classes. -/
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
theorem keep_left (h : Clan Eq L) (n : Nat) : Clan Eq (pad 2 L n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact agree ih

theorem keep_right (h : Clan Ne L) (n : Nat) : Clan Ne (pad 0 L n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact separate ih

end Ternary.PrimulaGuard
