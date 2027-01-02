import Ternary.NerineExtremeRange

/-! Complementing one answer exchanges those two values. -/
namespace Ternary.NerineExtreme
open Cycle Lift
set_option maxHeartbeats 20970000
set_option maxRecDepth 20976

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
theorem opposite {b : Bool} (h : Strict X (p::P))
    (g : Extreme X (p::P) b) :
    Extreme X ((fun z => !p z)::P) (!b) := by
  have t := halves X p P
  rw [trailing h _ (.refl _)] at t
  cases b <;> simp [Extreme] at g ⊢ <;> omega

end Ternary.NerineExtreme
