import Ternary.PeonyExtendCode

/-! Lift local representations with all duplicate positions. -/
namespace Ternary.PeonyMaximal
open Cycle Lift
set_option maxHeartbeats 22170000
set_option maxRecDepth 22176

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
def Valid (X : List α) (R B : List (α → Bool)) (D : List (Entry α)) :=
  ∀ d∈D, Rule X R B d

theorem lift_rules (h : Maximal X p R B Q) (a : S ⊆ Q) :
    ∃ D : List (Entry α), D.map Entry.out=S ∧ Valid X R B D := by
  induction S with
  | nil => exact ⟨[],rfl,by simp [Valid]⟩
  | cons q S ih =>
    obtain ⟨e,u,w⟩ := PeonyExtend.read h (a List.mem_cons_self)
    obtain ⟨D,g,l⟩ := ih (fun _ s => a (List.mem_cons_of_mem _ s))
    refine ⟨e::D,by rw [List.map_cons,g,u],?_⟩
    intro d t
    rcases List.mem_cons.mp t with rfl | r
    · exact w
    exact l _ r

end Ternary.PeonyMaximal
