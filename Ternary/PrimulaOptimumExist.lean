import Ternary.PrimulaConstructEquality

/-! The optimal cost is attained in every admissible dimension. -/
namespace Ternary.PrimulaOptimum
open Cycle Lift
set_option maxHeartbeats 23800000
set_option maxRecDepth 23806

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
theorem exists_cover (w : 0<k) (v : k≤d) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧ V.length=2^d ∧
      (∀ x, depth x<k → 0<tally U x) ∧ (∃ x, depth x=k ∧ tally U x=0) ∧
      2^k*(2*2^d)=2^k*(U++V).length+2^d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le v
  have h := PrimulaFormula.build k n
  have e := PrimulaFormula.readout k n
  exact ⟨_,_,h.1,h.2,second_cost w n,e.1,e.2,equality w n⟩

end Ternary.PrimulaOptimum
