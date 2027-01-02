import Ternary.OrchidScreenHalf

/-! Preserve the normalization for every admissible exterior test. -/
namespace Ternary.OrchidLift
open Cycle Lift
set_option maxHeartbeats 21770000
set_option maxRecDepth 21776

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
def ExactSample (C : List (Col α)) (Y W : List α) :=
  ∀ p X, Rail 2 C X (Y.filter p) → occ Y p=2^C.length*occ W p

theorem pull (b : i=0 ∨ i=1) (v : ExactSample C (Y.filter (c i)) W) :
    ExactSample (c::C) Y W := by
  intro p X h
  have w := step_at h i
  have e := balance h b
  rw [NemesiaExchange.commute] at w
  have a := v p _ w
  unfold occ at a ⊢
  rw [NemesiaExchange.commute] at a
  rw [e,a,List.length_cons,Nat.pow_succ]
  ac_rfl

end Ternary.OrchidLift
