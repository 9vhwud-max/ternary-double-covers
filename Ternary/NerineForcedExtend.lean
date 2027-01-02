import Ternary.NerineForcedDecode

/-! Recover a missing fourth answer without assigning new coordinates. -/
namespace Ternary.NerineForced
open Cycle Lift
set_option maxHeartbeats 21020000
set_option maxRecDepth 21026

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
theorem extend (h : Fair X P) (i : Integral X (p::P))
    (u : ¬Fair X (p::P)) (a : x∈X) (b : y∈X) (c : z∈X) (d : w∈X)
    (r : Quad P x y z w) : p w=(p x ^^ p y ^^ p z) := by
  obtain ⟨R,e,f,t⟩ := decode h i u
  rw [t _ a,t _ b,t _ c,t _ d,parity (weaken r e.subset)]
  exact (show ∀ i j k l : Bool, (i == (j ^^ k ^^ l)) =
    ((i == j) ^^ (i == k) ^^ (i == l)) from by decide) _ _ _ _

end Ternary.NerineForced
