import Ternary.NerineParityOne

/-! Strict balance tolerates an opposite answer. -/
namespace Ternary.NerineBias
open Cycle Lift
set_option maxHeartbeats 20990000
set_option maxRecDepth 20996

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
theorem strict_flip (h : Strict X (p::P)) :
    Strict X ((fun z => !p z)::P) := by
  intro S hs l
  rcases List.sublist_cons_iff.mp hs with e | ⟨R,rfl,e⟩
  · exact trailing h _ e
  have t := halves X p R
  rw [trailing h _ e,h _ (e.cons_cons p) l] at t
  omega

end Ternary.NerineBias
