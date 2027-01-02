import Ternary.OrchidCentreOrder

/-! Transfer the value of the small sample to each exterior site. -/
namespace Ternary.OrchidCentre
open Cycle Lift
set_option maxHeartbeats 21820000
set_option maxRecDepth 21826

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
abbrev atB (A B : Col α) (X : List α) (i j : Fin 3) := occ X (siteB A B i j)

theorem at_site (h : Board C A B X Y W) :
    atB A B Y i j=2^C.length*atB A B W i j := h.small.2.2 _ _

theorem zero_site (h : Board C A B X Y W) (a : atB A B W i j=0) :
    atB A B X i j=2*2^C.length :=
  OleariaCover.twice (h.sectionB _ _) (by
    change atB A B Y i j=0
    rw [at_site h,a,Nat.mul_zero])

theorem low_site (h : Board C A B X Y W) (a : atB A B W i j≤1) :
    2^C.length≤2*atB A B X i j := by
  have g : atB A B Y i j≤2^C.length := by
    rw [at_site h]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_of_eq (Nat.mul_one _))
  have t := OleariaFloor.middle (h.sectionB _ _) g
  unfold atB occ
  omega

end Ternary.OrchidCentre
