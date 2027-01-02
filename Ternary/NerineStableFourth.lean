import Ternary.NerineRealizeExact

/-! The ternary sum of observed answer vectors is observed. -/
namespace Ternary.NerineStable
open Cycle Lift
set_option maxHeartbeats 21070000
set_option maxRecDepth 21076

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
theorem fourth (h : Frame X P R) (a : x∈X) (b : y∈X) (c : z∈X) :
    ∃ w∈X, Quad P x y z w := by
  obtain ⟨w,d,e⟩ := realize h.2.1 (List.length_pos_of_mem a)
    (fun p => p x ^^ p y ^^ p z)
  exact ⟨w,d,h.2.2 x a y b z c w d e⟩

end Ternary.NerineStable
