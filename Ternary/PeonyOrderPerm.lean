import Ternary.PeonyOrderSwap

/-! Transport an arbitrary selection through a permutation. -/
namespace Ternary.PeonyOrder
open Cycle Lift
set_option maxHeartbeats 22060000
set_option maxRecDepth 22066

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
theorem transfer (e : P.Perm Q) (h : S.Sublist P) :
    ∃ R, R.Sublist Q ∧ S.Perm R := by
  induction e generalizing S with
  | nil => exact ⟨_,h,.refl _⟩
  | cons p _ ih =>
    rcases List.sublist_cons_iff.mp h with a | ⟨A,rfl,a⟩
    · obtain ⟨R,b,t⟩ := ih a
      exact ⟨_,b.cons p,t⟩
    obtain ⟨R,b,t⟩ := ih a
    exact ⟨_,b.cons_cons p,t.cons p⟩
  | swap _ _ _ => exact swap h
  | trans _ _ f g =>
    obtain ⟨R,b,t⟩ := f h
    obtain ⟨V,u,z⟩ := g b
    exact ⟨_,u,t.trans z⟩

end Ternary.PeonyOrder
