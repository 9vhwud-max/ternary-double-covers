import Ternary.PrimulaFreeFree

/-! The seven-quarters inequality is sharp in every dimension at least two. -/
namespace Ternary.PrimulaEquality
open Cycle Lift
set_option maxHeartbeats 23840000
set_option maxRecDepth 23846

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
open PrimulaFree
theorem second_level (v : 2≤d) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
      (∀ p∈NerineSignal.readout d, ∃ x∈V, p x=false) ∧ 4*(U++V).length=7*2^d := by
  obtain ⟨U,V,h,e,t,l,_,w⟩ := exists_cover (by decide : 0<2) v
  exact ⟨U,V,h,e,free h e t l,by omega⟩

end Ternary.PrimulaEquality
