import Ternary.PetuniaThinRadius

/-! The diameter bound holds also at exterior names. -/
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
structure Slim (D : List (Entry α)) : Prop where
  row : ∀ q, (arms D q).length≤2
  dist : ∀ q r, (splits D q r).length≤2

theorem slim (h : Model X p R B D) : Slim D := by
  refine ⟨radius h,?_⟩
  intro q r
  by_cases u : q∈R
  · by_cases v : r∈R
    · exact distance h u v
    have z : splits D q r=arms D q := by
      apply List.filter_congr
      intro d e
      simp [far h v e]
    rw [z]
    exact radius h q
  have z : splits D q r=arms D r := by
    apply List.filter_congr
    intro d e
    simp [far h u e]
  rw [z]
  exact radius h r

end Ternary.PetuniaThin
