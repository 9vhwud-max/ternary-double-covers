import Ternary.OrchidSplitClear

/-! Two rectangles with distinct missing rows and columns. -/
namespace Ternary.OrchidTwo
open Cycle Lift
set_option maxHeartbeats 21890000
set_option maxRecDepth 21896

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
theorem distinct (h : Board C A B X Y [x,y])
    (l : A 0 x=false) (r : A 1 y=false) (u : B 0 x=false) (v : B 1 y=false) :
    5*2^C.length≤2*X.length := by
  have n0 := zero_site (i:=0) (j:=1) h (by
    simp only [atB,step_occ,siteB,l,v,Bool.false_and,Bool.and_false,Bool.toNat_false]
    rfl)
  have n1 := zero_site (i:=1) (j:=0) h (by
    simp only [atB,step_occ,siteB,r,u,Bool.false_and,Bool.and_false,Bool.toNat_false]
    rfl)
  have n2 := low_site (i:=0) (j:=2) h (by
    simp only [atB,step_occ,siteB,l,Bool.false_and,Bool.toNat_false]
    simp [occ]
    exact (show ∀ c : Bool, c.toNat≤1 from by decide) _)
  have n3 := low_site (i:=1) (j:=2) h (by
    simp only [atB,step_occ,siteB,r,Bool.false_and,Bool.toNat_false]
    simp [occ]
    exact (show ∀ c : Bool, c.toNat≤1 from by decide) _)
  have n4 := low_site (i:=2) (j:=0) h (by
    simp only [atB,step_occ,siteB,u,Bool.and_false,Bool.toNat_false]
    simp [occ]
    exact (show ∀ c : Bool, c.toNat≤1 from by decide) _)
  have n5 := low_site (i:=2) (j:=1) h (by
    simp only [atB,step_occ,siteB,v,Bool.and_false,Bool.toNat_false]
    simp [occ]
    exact (show ∀ c : Bool, c.toNat≤1 from by decide) _)
  have e := borderB (left_right h.left).1 (left_right h.right).1
  omega

end Ternary.OrchidTwo
