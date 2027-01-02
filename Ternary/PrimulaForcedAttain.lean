import Ternary.PrimulaForcedLimit

/-! Two copies of the entire stock realize the last regime. -/
namespace Ternary.PrimulaForced
open Cycle Lift
set_option maxHeartbeats 23810000
set_option maxRecDepth 23816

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
theorem attain (d k : Nat) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
      (∀ x, depth x<k → 0<tally U x) ∧ (U++V).length=2*2^d := by
  refine ⟨stock d++stock d,[],?_,?_,?_,?_⟩
  · intro x
    rw [List.append_nil,count_join,stock_count]
  · exact sync (PrimulaSide.join (clan_stock _) (clan_stock _))
      (fun _ v => False.elim (List.not_mem_nil v))
  · intro x _
    rw [count_join,stock_count]
    decide
  rw [List.append_nil,List.length_append,stock_size]
  omega

end Ternary.PrimulaForced
