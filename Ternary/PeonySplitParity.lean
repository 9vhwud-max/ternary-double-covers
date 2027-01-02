import Ternary.PeonyMaximalReady

/-! A parity readout only uses its own positions. -/
namespace Ternary.PeonySplit
open Cycle Lift
set_option maxHeartbeats 22180000
set_option maxRecDepth 22186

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
def Agree (P : List (α → Bool)) (x y : α) := ∀ p∈P, p x=p y

theorem coincide (h : Agree P x y) (a : R⊆P) : code R x=code R y := by
  induction R with
  | nil => rfl
  | cons q R ih =>
    rw [more,more,h _ (a List.mem_cons_self),
      ih (fun _ v => a (List.mem_cons_of_mem _ v))]

end Ternary.PeonySplit
