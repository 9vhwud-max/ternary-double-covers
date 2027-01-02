import Ternary.PeonyTurnAvoid

/-! Two omissions cost at most two positions. -/
namespace Ternary.PeonyTurn
open Cycle Lift
set_option maxHeartbeats 22260000
set_option maxRecDepth 22266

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
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
theorem two (n : P.Nodup) (h : ∀ r∈P, r x=(test p r == test q r)) :
    (failed P x).length≤2 := by
  have w : ∀ r∈failed P x, r=p ∨ r=q := by
    intro r e
    obtain ⟨a,b⟩ := List.mem_filter.mp e
    by_cases u : p=r
    · exact Or.inl u.symm
    by_cases v : q=r
    · exact Or.inr v.symm
    simp [h _ a,test,u,v] at b
  have b : (failed P x).Nodup := n.sublist List.filter_sublist
  generalize failed P x=Z at w b ⊢
  match Z with
  | [] | [_] | [_,_] => simp
  | a::b::c::T =>
    have r := w a List.mem_cons_self
    have s := w b (List.mem_cons_of_mem _ List.mem_cons_self)
    have t := w c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.nodup_cons,List.mem_cons] at *
    rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> simp_all

end Ternary.PeonyTurn
