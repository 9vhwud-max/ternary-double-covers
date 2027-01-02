import Ternary.OrchidTwoAll

/-! An empty sample forces double demand at every site. -/
namespace Ternary.OrchidEmpty
open Cycle Lift
set_option maxHeartbeats 21900000
set_option maxRecDepth 21906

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
theorem nil_price (h : Board C A B X Y []) :
    9*2^C.length≤2*X.length := by
  have u (i j : Fin 3) : atB A B X i j=2*2^C.length := zero_site h rfl
  have e := totalB (left_right h.left).1 (left_right h.right).1
  simp only [u] at e
  omega

end Ternary.OrchidEmpty
