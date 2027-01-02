import Ternary.NerineWideSymbol

/-! Retain the common ordinary answer when omitting the next test. -/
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
def LinkBill (k : Nat) (C : List (Col α)) (P R : List (α → Bool)) :=
  ∀ X Y, Rail k C X Y →
    bill Y P+2^C.length*(keep X R).length=2^C.length*k

theorem skip (v : LinkBill k C P R) (c : Col α) :
    LinkBill k (c::C) P (c 0::R) := by
  intro X Y h
  have a := v _ _ (step_at h 0)
  have b := v _ _ (step_at h 1)
  rw [←same_first h.1] at b
  rw [step,←NerineWide.sum h.1,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
    Nat.mul_assoc,Nat.mul_assoc]
  omega

end Ternary.NerineJoin
