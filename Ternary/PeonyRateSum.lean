import Ternary.PeonyBillsPair

/-! Elementary accounting for a list of occurrences. -/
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
variable {β γ : Type}

theorem add (A : List β) (f g : β → Nat) :
    total A (fun a => f a+g a)=total A f+total A g := by
  induction A with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih];omega

theorem bound (A : List β) (f : β → Nat) (h : ∀ a∈A, f a≤n) :
    total A f≤n*A.length := by
  induction A with
  | nil => simp
  | cons b A ih =>
    rw [total_cons,List.length_cons,Nat.mul_succ]
    have a := h b List.mem_cons_self
    specialize ih (fun _ u => h _ (List.mem_cons_of_mem _ u))
    omega

theorem same_total (A : List β) (f g : β → Nat) (h : ∀ a∈A, f a=g a) :
    total A f=total A g := by
  induction A with
  | nil => rfl
  | cons _ _ ih =>
    rw [total_cons,total_cons,h _ List.mem_cons_self,
      ih (fun _ u => h _ (List.mem_cons_of_mem _ u))]

end Ternary.PeonyRate
