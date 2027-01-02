import Ternary.OrchidVolumeGlobal

/-! The four outer sites of a cross. -/
namespace Ternary.OrchidCount
open Cycle Lift
set_option maxHeartbeats 21840000
set_option maxRecDepth 21846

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
theorem armsB_row (a b c u v w : Bool)
    (l : a=true → b=true → c=false) (r : u=true → v=true → w=false) :
    (a && v).toNat+
      (a && w).toNat+
      (b && u).toNat+
      (c && u).toNat ≤
      2*1 := by
  revert a b c u v w
  decide

end Ternary.OrchidCount
