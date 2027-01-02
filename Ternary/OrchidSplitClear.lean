import Ternary.OrchidSplitSum

/-! An empty sample line costs three units. -/
namespace Ternary.OrchidSplit
open Cycle Lift
set_option maxHeartbeats 21880000
set_option maxRecDepth 21886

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
open OrchidSupport
open OrchidExtent
open OrchidCentre
open OrchidVolume
open OrchidCount
open OrchidPairs
open OrchidCorners
open OrchidBorder
theorem clear_row (h : Board C A B X Y W) (a : ∀ j, atB A B W i j=0) :
    3*2^C.length≤X.length := by
  have u := zero_site h (a 0)
  have v := zero_site h (a 1)
  have w := zero_site h (a 2)
  have e : Limited X (siteB A B i 0) (siteB A B i 1) (siteB A B i 2) := by
    intro x s p q
    simp only [siteB,Bool.and_eq_true] at p q
    have b := (left_right h.right).1 x s p.2 q.2
    simp [siteB,b]
  have z := line_sum e
  unfold atB at u v w
  omega

theorem clear_col (h : Board C A B X Y W) (a : ∀ j, atB A B W j i=0) :
    3*2^C.length≤X.length := by
  have u := zero_site h (a 0)
  have v := zero_site h (a 1)
  have w := zero_site h (a 2)
  have e : Limited X (siteB A B 0 i) (siteB A B 1 i) (siteB A B 2 i) := by
    intro x s p q
    simp only [siteB,Bool.and_eq_true] at p q
    have b := (left_right h.left).1 x s p.1 q.1
    simp [siteB,b]
  have z := line_sum e
  unfold atB at u v w
  omega

end Ternary.OrchidSplit
