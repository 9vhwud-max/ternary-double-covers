import Ternary.PrimulaEqualitySecond

/-! The three-halves inequality is sharp in every positive dimension. -/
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
theorem first_level (v : 1≤d) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
      2*(U++V).length=3*2^d := by
  obtain ⟨U,V,h,e,_,_,_,w⟩ := exists_cover (by decide : 0<1) v
  exact ⟨U,V,h,e,by omega⟩

end Ternary.PrimulaEquality
