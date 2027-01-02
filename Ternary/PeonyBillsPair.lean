import Ternary.PeonyBillsAll

/-! The legs are positionally disjoint, with no distinctness assumption. -/
namespace Ternary.PeonyBills
open Cycle Lift
set_option maxHeartbeats 22330000
set_option maxRecDepth 22336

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
def Apart (P Q : List (α → Bool)) := ∀ q∈P, q∉Q

theorem disjoint (s : ∀ q, (legs D q).length≤1) :
    D.Pairwise (fun d e => Apart d.leg e.leg) := by
  induction D with
  | nil => exact .nil
  | cons d D ih =>
    refine .cons ?_ (ih ?_)
    · intro e a q u v
      have b := s q
      have w := (List.length_filter_pos_iff (p:=fun f : Entry α => has f.leg q)).mpr
        ⟨e,a,present.mpr v⟩
      simp only [legs,List.filter_cons,present.mpr u,ite_true,List.length_cons] at b
      omega
    intro q
    have t := s q
    unfold legs at t ⊢
    rw [List.filter_cons] at t
    split at t <;> simp_all only [List.length_cons] <;> omega

end Ternary.PeonyBills
