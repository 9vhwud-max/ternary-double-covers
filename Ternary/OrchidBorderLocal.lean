import Ternary.OrchidCornersGlobal

/-! Missed endpoints and diagonal incidence on one rectangle. -/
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
theorem damageB_row (a b c u v w : Bool)
    (l : a=true → b=true → c=false) (r : u=true → v=true → w=false) :
    ((a && v) && !(a && u)).toNat+
      ((a && v) && !(b && v)).toNat+
      ((a && w) && !(a && u)).toNat+
      ((a && w) && !(c && w)).toNat+
      ((b && u) && !(b && v)).toNat+
      ((b && u) && !(a && u)).toNat+
      ((b && w) && !(b && v)).toNat+
      ((b && w) && !(c && w)).toNat+
      ((c && u) && !(c && w)).toNat+
      ((c && u) && !(a && u)).toNat+
      ((c && v) && !(c && w)).toNat+
      ((c && v) && !(b && v)).toNat+
      4*(a && u).toNat+
      4*(b && v).toNat+
      4*(c && w).toNat ≤
      8*1 := by
  revert a b c u v w
  decide

end Ternary.OrchidBorder
