import Ternary.PeonyGatepostParts

/-! Read a membership bit in the union of two masks. -/
namespace Ternary.PeonyGatepost
open Cycle Lift
set_option maxHeartbeats 22270000
set_option maxRecDepth 22276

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
theorem join (P Q : List (α → Bool)) (p : α → Bool) :
    has (P++Q) p=(has P p || has Q p) := by
  by_cases a : p∈P
  · rw [present.mpr (List.mem_append_left _ a),present.mpr a];rfl
  by_cases b : p∈Q
  · rw [present.mpr (List.mem_append_right _ b),present.mpr b];simp
  rw [absent.mpr a,absent.mpr b,absent.mpr (by simp [a,b])];rfl

theorem outside (h : Model X p R B D) (a : q∈B) : q∉R :=
  fun b => (parts h).2.2 q b a

end Ternary.PeonyGatepost
