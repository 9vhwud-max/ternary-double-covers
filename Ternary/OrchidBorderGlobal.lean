import Ternary.OrchidBorderLocal

/-! The total loss on all six tested lines. -/
namespace Ternary.OrchidBorder
open Cycle Lift
set_option maxHeartbeats 21870000
set_option maxRecDepth 21876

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
theorem damageB (l : Cap A X) (r : Cap B X) :
    miss X (siteB A B 0 1) (siteB A B 0 0)+
      miss X (siteB A B 0 1) (siteB A B 1 1)+
      miss X (siteB A B 0 2) (siteB A B 0 0)+
      miss X (siteB A B 0 2) (siteB A B 2 2)+
      miss X (siteB A B 1 0) (siteB A B 1 1)+
      miss X (siteB A B 1 0) (siteB A B 0 0)+
      miss X (siteB A B 1 2) (siteB A B 1 1)+
      miss X (siteB A B 1 2) (siteB A B 2 2)+
      miss X (siteB A B 2 0) (siteB A B 2 2)+
      miss X (siteB A B 2 0) (siteB A B 0 0)+
      miss X (siteB A B 2 1) (siteB A B 2 2)+
      miss X (siteB A B 2 1) (siteB A B 1 1)+
      4*atB A B X 0 0+
      4*atB A B X 1 1+
      4*atB A B X 2 2 ≤
      8*X.length := by
  induction X with
  | nil => simp [atB,occ,miss]
  | cons y X ih =>
    have v := damageB_row _ _ _ _ _ _ (l y List.mem_cons_self) (r y List.mem_cons_self)
    specialize ih (mono l (fun _ s => List.mem_cons_of_mem _ s))
      (mono r (fun _ s => List.mem_cons_of_mem _ s))
    simp only [atB,miss,step_occ,siteB,List.length_cons] at ih ⊢
    omega

end Ternary.OrchidBorder
