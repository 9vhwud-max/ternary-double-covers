import Ternary.NerineBiasFlip

/-! The residual strict and extreme conditions pass to the positive branch. -/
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
theorem pass {b : Bool} (h : Strict X (p::P)) (u : P≠[])
    (g : Extreme X (p::P) b) :
    Strict (X.filter p) P ∧ Extreme (X.filter p) P b := by
  have e : 2*(X.filter p).length=X.length := by
    have t := h [p] (.cons_cons p (List.nil_sublist _)) (by
      have y : 0<P.length := Nat.pos_of_ne_zero (fun e => u (List.eq_nil_of_length_eq_zero e))
      simp only [List.length_cons,List.length_nil]
      omega)
    rwa [next,zero] at t
  constructor
  · intro S a l
    have t := h _ (a.cons_cons p) (by simp [l])
    rw [next] at t
    omega
  · unfold Extreme at g ⊢
    rw [next] at g
    cases b <;> simp at g ⊢ <;> omega

end Ternary.NerineBias
