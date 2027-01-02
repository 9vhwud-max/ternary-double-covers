import Ternary.PeonyTopCeiling

/-! The residual test hits are paid by failed basis tests. -/
namespace Ternary.PeonyTop
open Cycle Lift
set_option maxHeartbeats 22220000
set_option maxRecDepth 22226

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
def active (D : List (Entry α)) (x : α) := D.filter (fun d => d.out x)
def failed (P : List (α → Bool)) (x : α) := P.filter (fun p => !p x)

theorem balance (h : Model X p R B D) (a : x∈X) :
    (active D x).length+(p x).toNat≤(failed (R++B) x).length+1 := by
  have g := capacity h a
  have t := (List.filter_append_perm (fun p : α → Bool => p x) (R++B)).length_eq
  simp only [List.filter_append,List.length_append] at t
  unfold yes table at g
  unfold failed active
  cases b : p x <;> simp only [List.filter_cons,b,List.filter_append,
    List.filter_map,List.length_map,List.length_append,List.length_cons,Bool.toNat_true,
    Bool.toNat_false,Function.comp_def,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> omega

end Ternary.PeonyTop
