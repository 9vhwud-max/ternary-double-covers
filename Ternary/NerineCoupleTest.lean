import Ternary.NerineRelationLaw

/-! Compare a fourth row to the ternary sum of three rows. -/
namespace Ternary.NerineCouple
open Cycle Lift
set_option maxHeartbeats 21010000
set_option maxRecDepth 21016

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
def Quad (P : List (α → Bool)) (x y z w : α) :=
  ∀ p ∈ P, p w = (p x ^^ p y ^^ p z)

theorem weaken (h : Quad P x y z w) (e : R ⊆ P) : Quad R x y z w :=
  fun p u => h p (e u)

end Ternary.NerineCouple
