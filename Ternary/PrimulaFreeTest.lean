import Ternary.PrimulaBottomBottom

/-! A universal test doubles a singleton. -/
namespace Ternary.PrimulaFree
open Cycle Lift
set_option maxHeartbeats 23830000
set_option maxRecDepth 23836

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
open PrimulaConstruct
open PrimulaOptimum
open PrimulaForced
open PrimulaBottom
theorem doubled {p : α → Bool} {X : List α} (v : ∀ x∈X, p x=true) :
    NerineBudget.bill X [p]=2*X.length := by
  have l : X.filter p=X := List.filter_eq_self.mpr v
  rw [NerineBudget.next,NerineBudget.zero,l]

end Ternary.PrimulaFree
