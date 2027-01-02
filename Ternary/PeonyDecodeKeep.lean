import Ternary.PeonySplitSame

/-! The positive region as a single filter. -/
namespace Ternary.PeonyDecode
open Cycle Lift
set_option maxHeartbeats 22190000
set_option maxRecDepth 22196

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
theorem keep_filter (X : List α) (P : List (α → Bool)) :
    keep X P=X.filter (fun x => P.all (fun p => p x)) := by
  induction P generalizing X with
  | nil => exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons p P ih =>
    rw [step,ih,List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _

end Ternary.PeonyDecode
