import Ternary.NerineFibreSize

/-! Characterize the common detecting width by any occupied cell. -/
namespace Ternary.NerineFibre
open Cycle Lift
set_option maxHeartbeats 21080000
set_option maxRecDepth 21086

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
open NerineRelation
open NerineCouple
open NerineForced
open NerineExtract
open NerineBasis
open NerineCells
open NerineRealize
open NerineStable
theorem count (i : Integral X P) :
    ∃ n≤P.length, ∀ x∈X, 2^n * (cell X P x).length=X.length := by
  obtain ⟨R,h⟩ := frame i
  exact ⟨R.length,h.1.length_le,fun _ a => size h a⟩

end Ternary.NerineFibre
