import Ternary.OrchidActualTail

/-! Track a positional selection through a transposition. -/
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
theorem swap (h : S.Sublist (p::q::P)) :
    ∃ R, R.Sublist (q::p::P) ∧ S.Perm R := by
  rcases List.sublist_cons_iff.mp h with a | ⟨A,rfl,a⟩
  · exact ⟨S,a.trans (List.Sublist.cons_cons q ((List.Sublist.refl P).cons p)),.refl _⟩
  rcases List.sublist_cons_iff.mp a with b | ⟨R,rfl,b⟩
  · exact ⟨_,(b.cons_cons p).cons q,.refl _⟩
  exact ⟨_,(b.cons_cons p).cons_cons q,.swap _ _ _⟩

end Ternary.PeonyOrder
