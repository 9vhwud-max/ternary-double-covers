import Ternary.OrchidFrameBoard

/-! Every occurrence misses one exterior letter on each side. -/
namespace Ternary.OrchidSupport
open Cycle Lift
set_option maxHeartbeats 21800000
set_option maxRecDepth 21806

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
open OrchidLines
open OrchidMoney
open OrchidMass
open OrchidScreen
open OrchidLift
open OrchidEntry
open OrchidFrame
theorem omits (h : Cap A X) (e : x∈X) : ∃ i, A i x=false := by
  cases p : A 0 x
  · exact ⟨_,p⟩
  cases q : A 1 x
  · exact ⟨_,q⟩
  exact ⟨2,h _ e p q⟩

theorem missing (h : Board C A B X Y W) (v : x∈W) :
    (∃ i, A i x=false) ∧ ∃ j, B j x=false := by
  have e : x∈X++Y := List.mem_append_right _ (h.small.1.subset v)
  exact ⟨omits h.left e,omits h.right e⟩

end Ternary.OrchidSupport
