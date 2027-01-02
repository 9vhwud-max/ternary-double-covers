import Ternary.OrchidBorderGlobal

/-! A three-site bound on one sublist. -/
namespace Ternary.OrchidSplit
open Cycle Lift
set_option maxHeartbeats 21880000
set_option maxRecDepth 21886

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
theorem line_sum (h : Limited X p q s) :
    occ X p+occ X q+occ X s≤2*X.length := by
  induction X with
  | nil => exact Nat.le_refl 0
  | cons x X ih =>
    have v := h x List.mem_cons_self
    specialize ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    rw [step_occ,step_occ,step_occ,List.length_cons]
    have t := (show ∀ a b c : Bool, (a=true → b=true → c=false) →
      a.toNat+b.toNat+c.toNat≤2 by decide) _ _ _ v
    omega

end Ternary.OrchidSplit
