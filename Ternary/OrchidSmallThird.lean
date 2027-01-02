import Ternary.OrchidThinTurn

/-! Each pair of omitted letters forces the third rectangle. -/
namespace Ternary.OrchidSmall
open Cycle Lift
set_option maxHeartbeats 21960000
set_option maxRecDepth 21966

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
open OrchidSites
open OrchidTop
open OrchidLight
open OrchidThin
theorem opposite (h : Full A B [x,y,z])
    (u : A i x=false) (v : A j y=false) (w : A a z=false)
    (l : B b x=false) (m : B e y=false) (n : B f z=false) :
    (A i z=true ∧ B e z=true) ∧ (A i y=true ∧ B f y=true) ∧
    (A j z=true ∧ B b z=true) ∧ (A j x=true ∧ B f x=true) ∧
    (A a y=true ∧ B b y=true) ∧ (A a x=true ∧ B e x=true) := by
  have xy := occupied h i e
  have xz := occupied h i f
  have yx := occupied h j b
  have yz := occupied h j f
  have zx := occupied h a b
  have zy := occupied h a e
  simp [u,m] at xy
  simp [u,n] at xz
  simp [v,l] at yx
  simp [v,n] at yz
  simp [w,l] at zx
  simp [w,m] at zy
  exact ⟨xy,xz,yx,yz,zx,zy⟩

end Ternary.OrchidSmall
