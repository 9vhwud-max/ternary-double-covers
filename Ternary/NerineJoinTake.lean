import Ternary.NerineJoinSkip

/-! Retain the third answer when selecting the next test. -/
namespace Ternary.NerineJoin
open Cycle Lift
set_option maxHeartbeats 21150000
set_option maxRecDepth 21156

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
theorem take (v : LinkBill k C P R) (c : Col α) :
    LinkBill k (c::C) (c 2::P) (c 2::R) := by
  intro X Y h
  have a := v _ _ (step_at h 2)
  rw [step,next,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
    Nat.mul_assoc,Nat.mul_assoc]
  omega

end Ternary.NerineJoin
