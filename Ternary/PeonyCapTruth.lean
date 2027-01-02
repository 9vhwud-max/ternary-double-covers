import Ternary.PeonyTopBalance

/-! No failure gives even parity. -/
namespace Ternary.PeonyCap
open Cycle Lift
set_option maxHeartbeats 22230000
set_option maxRecDepth 22236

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
theorem truth (h : ∀ p∈P, p x=true) : code P x=true := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    rw [more,h q List.mem_cons_self,ih (fun _ a => h _ (List.mem_cons_of_mem _ a))]
    rfl

theorem no_fail (h : ∀ p∈P, p x=true) : failed P x=[] := by
  apply List.filter_eq_nil_iff.mpr
  exact fun p a => by simp [h p a]

end Ternary.PeonyCap
