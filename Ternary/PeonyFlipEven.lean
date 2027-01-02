import Ternary.PeonyWingsFlip

/-! A one-bit answer on every sublist. -/
namespace Ternary.PeonyFlip
open Cycle Lift
set_option maxHeartbeats 22250000
set_option maxRecDepth 22256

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
theorem flip_code (n : P.Nodup) (h : ∀ r∈P, r x=test p r) :
    code P x=(!has P p) := by
  induction P with
  | nil => simp [code,has]
  | cons q P ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    rw [more,h q List.mem_cons_self,ih v (fun _ s => h _ (List.mem_cons_of_mem _ s))]
    by_cases e : p=q
    · subst q
      simp [has,test,u]
    simp [test,has,e]

end Ternary.PeonyFlip
