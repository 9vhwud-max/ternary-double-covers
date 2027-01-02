import Ternary.PrimulaFormulaBuild

/-! Every padded example is synchronized and has the required depth. -/
namespace Ternary.PrimulaFormula
open Cycle Lift
set_option maxHeartbeats 23770000
set_option maxRecDepth 23776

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
theorem readout (k n : Nat) : (∀ x, depth x<k → 0<tally (first k n) x) ∧
    ∃ x, depth x=k ∧ tally (first k n) x=0 :=
  ⟨preserve low n,hole k n⟩

end Ternary.PrimulaFormula
