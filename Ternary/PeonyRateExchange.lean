import Ternary.PeonyRateSum

/-! Count the incidences of a rectangular Boolean table in either order. -/
namespace Ternary.PeonyRate
open Cycle Lift
set_option maxHeartbeats 22340000
set_option maxRecDepth 22346

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
open PeonyTurn
open PeonyGatepost
open PeonyRight
open PeonyHeld
open PeonyCode
open PeonyLock
open PeonySale
open PeonyBills
theorem indicator {β : Type} (A : List β) (p : β → Bool) :
    total A (fun a => (p a).toNat)=(A.filter p).length := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    cases h : p b <;> simp [h,ih,Nat.add_comm]

theorem exchange {β γ : Type} (A : List β) (C : List γ) (f : β → γ → Bool) :
    total A (fun a => (C.filter (f a)).length)=
      total C (fun c => (A.filter (fun a => f a c)).length) := by
  induction A with
  | nil =>
    apply Eq.symm
    exact Nat.eq_zero_of_le_zero (Nat.le_trans
      (bound _ _ (n:=0) (fun _ _ => Nat.zero_le _)) (by simp))
  | cons b A ih =>
    rw [total_cons,ih,← indicator,← add]
    apply same_total
    intro c _
    cases h : f b c <;> simp [h,Nat.add_comm]

end Ternary.PeonyRate
