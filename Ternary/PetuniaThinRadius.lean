import Ternary.PeonyOverallModel

/-! Extend the radius bound to arbitrary names. -/
namespace Ternary.PetuniaThin
open Cycle Lift
set_option maxHeartbeats 22390000
set_option maxRecDepth 22396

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
theorem far (h : Model X p R B D) (u : q∉R) (e : a∈D) :
    has a.arm q=false := absent.mpr (fun z => u ((h.2 _ e).1.subset z))

theorem radius (h : Model X p R B D) (q : α → Bool) :
    (arms D q).length≤2 := by
  by_cases w : q∈R
  · exact at_most_two h w
  have e : arms D q=[] := List.filter_eq_nil_iff.mpr (fun d u => by simp [far h w u])
  rw [e]
  exact Nat.zero_le _

end Ternary.PetuniaThin
