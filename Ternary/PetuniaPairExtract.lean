import Ternary.PetuniaPairRelations

/-! Expose a meeting pair when the family is not disjoint. -/
namespace Ternary.PetuniaPair
open Cycle Lift
set_option maxHeartbeats 22400000
set_option maxRecDepth 22406

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaThin
theorem extract (w : ¬Free D) :
    ∃ a b E, D.Perm (a::b::E) ∧ Meet a b := by
  induction D with
  | nil => exact False.elim (w .nil)
  | cons a D ih =>
    by_cases h : Free D
    · apply Classical.byContradiction
      intro z
      apply w
      refine .cons ?_ h
      intro b v
      obtain ⟨E,e⟩ := gather v
      exact fun q u t => z ⟨a,b,E,e.cons a,q,u,t⟩
    obtain ⟨b,c,E,e,t⟩ := ih h
    exact ⟨b,c,a::E,(e.cons a).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons b (List.Perm.swap _ _ _))),t⟩

end Ternary.PetuniaPair
