import Ternary.PrimulaFreeTest

/-! Recover failure of universality from the second depth threshold. -/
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
theorem free (h : Double (U++V)) (e : Synced U V) (v : V.length=2^d)
    (l : ∀ x, depth x<2 → 0<tally U x) :
    ∀ p∈NerineSignal.readout d, ∃ x∈V, p x=false := by
  intro p w
  apply Classical.byContradiction
  intro b
  have f : ∀ x∈V, p x=true := by
    intro x a
    cases t : p x with
    | false => exact False.elim (b ⟨x,a,t⟩)
    | true => rfl
  have u := (PrimroseHole.criterion h e).mpr l [p] (List.singleton_sublist.mpr w)
    (by rw [Nat.one_mul,doubled f,v])
  exact (by decide : ¬2≤1) u

end Ternary.PrimulaFree
