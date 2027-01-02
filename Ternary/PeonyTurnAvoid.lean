import Ternary.PeonyFlipToggle

/-! Count the failed positions when a basis answer is omitted. -/
namespace Ternary.PeonyTurn
open Cycle Lift
set_option maxHeartbeats 22260000
set_option maxRecDepth 22266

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
theorem avoid (n : P.Nodup) (h : ∀ r∈P, r x=test p r) :
    (failed P x).length≤1 := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons q P ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    have b : ∀ r∈P, r x=test p r := fun _ e => h _ (List.mem_cons_of_mem _ e)
    by_cases a : p=q
    · subst p
      have w : ∀ r∈P, r x=true := by
        intro r e
        have l : q≠r := fun z => u (z ▸ e)
        simp [b r e,test,l]
      have z := no_fail w
      unfold failed at z ⊢
      rw [List.filter_cons,z]
      split <;> simp
    specialize ih v b
    simpa only [failed,List.filter_cons,h _ List.mem_cons_self,test,ite_eq_right a,
      Bool.not_true,Bool.false_eq_true,ite_false] using ih

end Ternary.PeonyTurn
