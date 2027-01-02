import Ternary.OrchidSmallOrder

/-! The aligned sample has a unique nine-site profile. -/
namespace Ternary.OrchidUnite
open Cycle Lift
set_option maxHeartbeats 21970000
set_option maxRecDepth 21976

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
open OrchidSmall
def Pattern (A B : Col α) (W : List α) :=
  ∀ i j, atB A B W i j = if i=j then 2 else 1

theorem nil_occ (p : α → Bool) : occ [] p=0 := rfl

theorem fixed (h : Full A B [x,y,z])
    (u : A 0 x=false) (v : A 1 y=false) (w : A 2 z=false)
    (l : B 0 x=false) (m : B 1 y=false) (n : B 2 z=false) :
    Pattern A B [x,y,z] := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,⟨h7,h8⟩,⟨h9,h10⟩,⟨h11,h12⟩⟩ :=
    opposite h u v w l m n
  intro i j
  have all : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
    simp only [atB,step_occ,nil_occ,siteB,u,v,w,l,m,n,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] <;>
    decide

end Ternary.OrchidUnite
