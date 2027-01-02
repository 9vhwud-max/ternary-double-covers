import Ternary.PeonyCapNegative

/-! The fair basis contains no repeated predicate. -/
namespace Ternary.PeonyWings
open Cycle Lift
set_option maxHeartbeats 22240000
set_option maxRecDepth 22246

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
theorem unique (h : Fair X P) (w : 0<X.length) : P.Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons p P ih =>
    have s := NerineChild.remain h
    have v := NerineChild.half h
    have a := drop h ((List.Sublist.refl P).cons p)
    refine List.nodup_cons.mpr ⟨?_,ih a⟩
    intro e
    have z := s [p] (List.singleton_sublist.mpr e)
    rw [next,zero,List.filter_filter] at z
    have b : (X.filter fun a => p a && p a)=X.filter p := List.filter_congr (fun x _ => by simp)
    rw [b] at z
    omega

end Ternary.PeonyWings
