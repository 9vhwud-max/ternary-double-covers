import Ternary.OrchidUnitePattern

/-! Put any full sample of size three in that form. -/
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
theorem align (p : Board C A B X Y [x,y,z]) (h : Full A B [x,y,z]) :
    ∃ A' B', Board C A' B' X Y [x,y,z] ∧ Pattern A' B' [x,y,z] := by
  obtain ⟨⟨i,u⟩,b,l⟩ := missing p List.mem_cons_self
  obtain ⟨⟨j,v⟩,e,m⟩ := missing p (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨a,w⟩,f,n⟩ := missing p
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨r,s⟩ := distinct_omissions h u v w l m n
  exact ⟨_,_,move p r s,fixed (move_full h i j a b e f) u v w l m n⟩

end Ternary.OrchidUnite
