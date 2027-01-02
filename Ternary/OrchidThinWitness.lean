import Ternary.OrchidLightHole

/-! Separate the three positions in an occupied cell. -/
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
theorem occupied (h : Full A B [x,y,z]) (i j : Fin 3) :
    (A i x=true ∧ B j x=true) ∨ (A i y=true ∧ B j y=true) ∨
    (A i z=true ∧ B j z=true) := by
  have t := h i j
  simp only [atB,step_occ,siteB] at t
  by_cases r : A i x=true ∧ B j x=true
  · exact Or.inl r
  by_cases s : A i y=true ∧ B j y=true
  · exact Or.inr (Or.inl s)
  right;right
  have a : (A i x && B j x)=false := Bool.eq_false_iff.mpr (fun b => r (Bool.and_eq_true _ _ |>.mp b))
  have b : (A i y && B j y)=false := Bool.eq_false_iff.mpr (fun b => s (Bool.and_eq_true _ _ |>.mp b))
  cases v : (A i z && B j z)
  · rw [a,b,v] at t
    exact False.elim (Nat.not_lt_zero _ t)
  exact (Bool.and_eq_true _ _).mp v

end Ternary.OrchidThin
