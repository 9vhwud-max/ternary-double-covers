import Ternary.SorrelTravelForm

/-! Two ways to expose the three indices. -/
namespace Ternary.SorrelTravel
open Cycle Lift
set_option maxHeartbeats 14150000
set_option maxRecDepth 14156

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
theorem exchange (L : List ι) (F : Pay ι) :
    tri L F=tot L (fun x => tot (pairs L) (fun e => if fresh x e then F x e else 0)) :=
  swap _ _ _

theorem expand (L : List ι) (F : Pay ι) :
    tri L F=tot L (fun y => tot L (fun z => tot L (fun x =>
      if x≠y ∧ x≠z ∧ y≠z then F x (y,z) else 0))) := by
  unfold tri
  rw [SorrelExchange.openPairs]
  apply SorrelSum.same
  intro y _
  apply SorrelSum.same
  intro z _
  by_cases h : z=y
  · rw [ite_eq_left h]
    simp only [h,ne_eq,not_true_eq_false,and_false,ite_false,SorrelSum.zero]
  rw [ite_eq_right h]
  apply SorrelSum.same
  intro x _
  simp only [fresh]
  grind

end Ternary.SorrelTravel
