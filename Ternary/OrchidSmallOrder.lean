import Ternary.OrchidSmallThird

/-! Both triples of omitted letters are permutations. -/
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
theorem distinct_omissions (h : Full A B [x,y,z])
    (u : A i x=false) (v : A j y=false) (w : A a z=false)
    (l : B b x=false) (m : B e y=false) (n : B f z=false) :
    All3 i j a ∧ All3 b e f := by
  obtain ⟨xy,xz,yx,yz,zx,zy⟩ := opposite h u v w l m n
  constructor
  · apply order3
    · rintro rfl; simp [v] at xz
    · rintro rfl; simp [w] at xy
    · rintro rfl; simp [w] at yx
  apply order3
  · rintro rfl; simp [m] at zx
  · rintro rfl; simp [n] at yx
  · rintro rfl; simp [n] at xy

end Ternary.OrchidSmall
