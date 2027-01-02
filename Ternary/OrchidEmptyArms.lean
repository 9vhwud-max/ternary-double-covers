import Ternary.OrchidEmptyNone

/-! Use the two omitted letters of a singleton sample. -/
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
theorem one_price (h : Board C A B X Y [x])
    (a : A 0 x=false) (b : B 0 x=false) : 4*2^C.length≤X.length := by
  have u (i : Fin 3) : atB A B X 0 i=2*2^C.length := by
    apply zero_site h
    simp [atB,occ,siteB,a]
  have v (i : Fin 3) : atB A B X i 0=2*2^C.length := by
    apply zero_site h
    simp [atB,occ,siteB,b]
  have e := armsB (left_right h.left).1 (left_right h.right).1
  rw [u,u,v,v] at e
  omega

end Ternary.OrchidEmpty
