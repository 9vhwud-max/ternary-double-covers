import Ternary.PrimulaOptimumOptimum

/-! Beyond the dimension the cost is two full cubes. -/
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
theorem limit (h : Double (U++V)) (e : Synced U V) (v : d<k)
    (s : ∀ x, depth x<k → 0<tally U x) : 2*2^d≤(U++V).length := by
  apply Nat.le_of_not_gt
  intro t
  obtain ⟨x,f,_⟩ := PrimrosePhysical.depth_bound h e t
  exact (Nat.ne_of_gt (s x (Nat.lt_of_le_of_lt (height x) v))) f

end Ternary.PrimulaForced
