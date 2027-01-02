import Ternary.PeonyRateExchange

/-! A positional sublist is its membership filter inside a basis. -/
namespace Ternary.PeonyTwo
open Cycle Lift
set_option maxHeartbeats 22350000
set_option maxRecDepth 22356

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
theorem submask (n : P.Nodup) (h : S.Sublist P) :
    P.filter (has S)=S := by
  induction h with
  | slnil => rfl
  | @cons P S p u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    have z := absent.mpr (fun w => a (u.subset w))
    rw [List.filter_cons,z,ih b];rfl
  | @cons_cons P S p u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    have z : S.filter (has (p::P))=S.filter (has P) := by
      apply List.filter_congr
      intro q w
      have e : q≠p := fun v => a (v ▸ w)
      simp [has,e]
    rw [List.filter_cons,present.mpr List.mem_cons_self,z,ih b];rfl

end Ternary.PeonyTwo
