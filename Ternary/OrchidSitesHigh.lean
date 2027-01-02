import Ternary.OrchidShapeSmall

/-! Every site already has two sample hits. -/
namespace Ternary.OrchidSites
open Cycle Lift
set_option maxHeartbeats 21920000
set_option maxRecDepth 21926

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
open OrchidSplit
open OrchidTwo
open OrchidEmpty
open OrchidShape
theorem high (h : Board C A B X Y W)
    (v : ∀ i j, 2≤atB A B W i j) : 9*2^C.length≤2*Y.length := by
  have u (i j : Fin 3) : 2*2^C.length≤atB A B Y i j := by
    rw [at_site h,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (v _ _)
  have e := totalB (left_right h.left).2 (left_right h.right).2
  have h0 := u 0 0
  have h1 := u 0 1
  have h2 := u 0 2
  have h3 := u 1 0
  have h4 := u 1 1
  have h5 := u 1 2
  have h6 := u 2 0
  have h7 := u 2 1
  have h8 := u 2 2
  omega

end Ternary.OrchidSites
