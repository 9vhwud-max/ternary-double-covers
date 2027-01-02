import Ternary.PrimulaPadWitness

/-! The padded puncture has a hole at its certified depth. -/
namespace Ternary.PrimulaPad
open Cycle Lift
set_option maxHeartbeats 23760000
set_option maxRecDepth 23766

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
theorem hole (k n : Nat) :
    ∃ x, depth x=k ∧ tally (pad 2 (punctured k) n) x=0 := by
  obtain ⟨x,h,v⟩ := witness (high k) n 2 (punctured k)
  have a := patch (high k)
  have b := top k
  rw [corner_count] at a
  simp [b] at a
  exact ⟨x,h.trans b,v.trans a⟩

end Ternary.PrimulaPad
