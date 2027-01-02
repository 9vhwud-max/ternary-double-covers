import Ternary.PetuniaContextPermute

/-! No third column passes on a common bit of the first two. -/
namespace Ternary.PetuniaContext
open Cycle Lift
set_option maxHeartbeats 22410000
set_option maxRecDepth 22416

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
open PetuniaPair
theorem joint (h : Near a b D) (u : q∈a.arm) (v : q∈b.arm) :
    arms D q=[] := by
  have t := h.1.row q
  simp only [arms,List.filter_cons,present.mpr u,present.mpr v,ite_true,
    List.length_cons] at t
  exact List.eq_nil_of_length_eq_zero (by unfold arms;omega)

theorem unused (h : Near a b D) (u : q∈a.arm) (v : q∈b.arm)
    (w : d∈D) : has d.arm q=false := by
  have m : ¬has d.arm q=true := List.filter_eq_nil_iff.mp (joint h u v) _ w
  cases e : has d.arm q
  · rfl
  exact False.elim (m e)

end Ternary.PetuniaContext
