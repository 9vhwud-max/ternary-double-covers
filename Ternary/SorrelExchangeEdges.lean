import Ternary.SorrelExchangePosition

/-! The ordered off-diagonal list. -/
namespace Ternary.SorrelExchange
open Cycle Lift
set_option maxHeartbeats 13740000
set_option maxRecDepth 13746

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
theorem takeIf (L : List ι) (p : ι → Bool) (f : ι → Rat) :
    tot (L.filter p) f=tot L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h : p x <;>
      simp [h,SorrelSum.cons,ih,Rat.zero_add]

def pairs [DecidableEq ι] (L : List ι) : List (ι×ι) :=
  L.flatMap fun x => (L.filter (fun y => decide (y≠x))).map fun y => (x,y)

theorem openPairs [DecidableEq ι] (L : List ι) (f : ι×ι → Rat) :
    tot (pairs L) f =
    tot L (fun x => tot L (fun y => if y=x then 0 else f (x,y))) := by
  simp only [pairs,flat,reindex,takeIf,decide_eq_true_eq,ite_not]

theorem member [DecidableEq ι] {x y : ι} :
    (x,y)∈pairs L ↔ x∈L ∧ y∈L ∧ y≠x := by
  simp [pairs, List.mem_flatMap, and_assoc, and_left_comm, and_comm]

theorem diagonal [DecidableEq ι] (d : L.Nodup) (f : ι×ι → Rat) :
    tot L (fun x => tot L (fun y => f (x,y))) =
      tot L (fun x => f (x,x))+tot (pairs L) f := by
  rw [openPairs,←SorrelSum.plus]
  apply SorrelSum.same
  intro x m
  rw [←SorrelSum.single d m (fun i => f (x,i)),←SorrelSum.plus]
  apply SorrelSum.same
  intro y _
  split <;> simp [Rat.add_zero,Rat.zero_add]

end Ternary.SorrelExchange
