import Ternary.OrchidBoundFinal

/-! Any two columns can be chosen as the exterior. -/
namespace Ternary.OrchidBound
open Cycle Lift
set_option maxHeartbeats 22040000
set_option maxRecDepth 22046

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
open OrchidUnite
open OrchidCensus
open OrchidAlignment
open OrchidCounts
open OrchidBill
open OrchidRatio
open OrchidCase
theorem reorder {D : List (Col α)} (h : Proper D (X++Y))
    (l : Grid 2 D (X++Y)) (g : D.Perm (A::B::C)) (e : Links C X Y) :
    13*2^D.length≤12*(X++Y).length := by
  have w := plane_bound (A:=A) (B:=B) (C:=C) (X:=X) (Y:=Y)
    ⟨e,NemesiaSupport.perm_good h g,NemesiaExchange.perm_columns g l⟩
  rw [g.length_eq,List.length_cons,List.length_cons,Nat.pow_succ,Nat.pow_succ]
  omega

end Ternary.OrchidBound
