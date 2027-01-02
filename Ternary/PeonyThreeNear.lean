import Ternary.PeonyTwoLoad

/-! A row pays nothing against itself. -/
namespace Ternary.PeonyThree
open Cycle Lift
set_option maxHeartbeats 22360000
set_option maxRecDepth 22366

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
open PeonyRate
open PeonyTwo
theorem reorder (h : P.Perm Q) (f : (α → Bool) → Nat) : total P f=total Q f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap _ _ _ => simp only [total_cons];omega
  | trans _ _ a b => exact a.trans b

theorem near (h : Model X p R B D) (a : q∈R) :
    total R (fun r => (splits D q r).length)≤2*(R.length-1) := by
  obtain ⟨S,w,u⟩ := pick a
  have t := bound S (fun r => (splits D q r).length)
    (fun r b => distance h a (w.mem_iff.mpr (List.mem_cons_of_mem _ b)))
  have v : splits D q q=[] := by simp [splits]
  have z : total R (fun r => (splits D q r).length)=
      total (q::S) (fun r => (splits D q r).length) :=
    reorder w _
  rw [z,total_cons,v,List.length_nil]
  omega

end Ternary.PeonyThree
