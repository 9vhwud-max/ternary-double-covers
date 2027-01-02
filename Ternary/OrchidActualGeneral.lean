import Ternary.OrchidBoundReorder

/-! Apply the exterior result to arbitrary lists of actual boxes. -/
namespace Ternary.OrchidActual
open Cycle Lift
set_option maxHeartbeats 22050000
set_option maxRecDepth 22056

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
open OrchidBound
theorem general {X Y L : List (Box d)} {A B : Col (Box d)}
    {C : List (Col (Box d))} (h : Double L) (p : (X++Y).Perm L)
    (g : (NerineExact.columns d).Perm (A::B::C)) (e : Links C X Y) :
    13*2^d≤12*L.length := by
  have v : Grid 2 (NerineExact.columns d) (X++Y) := by
    apply NerineEscort.level_two (B:=fun b : Box d => b) h
    simpa using p
  have u := reorder (NemesiaWord.proper (NerineEscort.match_all _ _)) v g e
  rw [NerineTransfer.table_size,p.length_eq] at u
  exact u

end Ternary.OrchidActual
