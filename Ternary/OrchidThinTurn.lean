import Ternary.OrchidThinWitness

/-! Relabelling preserves the coverage of all nine sites. -/
namespace Ternary.OrchidThin
open Cycle Lift
set_option maxHeartbeats 21950000
set_option maxRecDepth 21956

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
theorem move_full (h : Full A B W) (a b c i j k : Fin 3) :
    Full (fun u => A (turn a b c u)) (fun u => B (turn i j k u)) W :=
  fun _ _ => h _ _

end Ternary.OrchidThin
