import Ternary.PetuniaBaseExternal

/-! A later arm can only meet a one-sided bit. -/
namespace Ternary.PetuniaPairing
open Cycle Lift
set_option maxHeartbeats 22430000
set_option maxRecDepth 22436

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
open PetuniaContext
open PetuniaBase
def Left (a b : Entry α) (q : α → Bool) := q∈a.arm ∧ q∉b.arm

theorem either (h : Near a b D) (w : d∈D) (t : q∈d.arm) :
    Left a b q ∨ Left b a q := by
  by_cases u : q∈a.arm
  · exact Or.inl ⟨u,fun v => (absent.mp (unused h u v w)) t⟩
  by_cases v : q∈b.arm
  · exact Or.inr ⟨v,u⟩
  exact False.elim (absent.mp (external h u v w) t)

theorem left_load (h : Near a b D) (w : Left a b q) :
    (arms D q).length≤1 := by
  have t := h.1.row q
  simp only [arms,List.filter_cons,present.mpr w.1,absent.mpr w.2,ite_true,
    Bool.false_eq_true,ite_false,List.length_cons] at t
  unfold arms
  omega

end Ternary.PetuniaPairing
