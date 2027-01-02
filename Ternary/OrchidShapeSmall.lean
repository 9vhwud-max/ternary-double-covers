import Ternary.OrchidShapeSingle

/-! Every sample with at most two occurrences has extra cost. -/
namespace Ternary.OrchidShape
open Cycle Lift
set_option maxHeartbeats 21910000
set_option maxRecDepth 21916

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
theorem small (h : Board C A B X Y W) (w : W.length≤2) :
    9*2^C.length≤2*(X.length+Y.length) := by
  have p := h.small.2.1
  cases W with
  | nil => have t := nil_price h;omega
  | cons x W =>
    cases W with
    | nil =>
      have t := single h
      simp only [List.length_cons,List.length_nil] at p
      omega
    | cons y W =>
      have a : W=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at w;omega)
      subst W
      have t := two h
      simp only [List.length_cons,List.length_nil] at p
      omega

end Ternary.OrchidShape
