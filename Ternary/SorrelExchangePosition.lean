import Ternary.SorrelSumPrice

/-! Exchanging two finite lists of observations. -/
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
theorem swap (A : List α) (B : List β) (f : α → β → Rat) :
    tot A (fun i => tot B (f i))=tot B (fun j => tot A (fun i => f i j)) := by
  induction A with
  | nil => simp only [SorrelSum.empty,SorrelSum.zero]
  | cons i A ih =>
    simp only [SorrelSum.cons,SorrelSum.plus]
    exact congrArg (fun x => tot B (f i)+x) ih

theorem times (A : List α) (B : List β) (f : α → Rat) (g : β → Rat) :
    tot A f*tot B g=tot A (fun i => tot B (fun j => f i*g j)) := by
  simp only [SorrelSum.scale B,SorrelSum.right A]

theorem join (A B : List ι) (f : ι → Rat) :
    tot (A++B) f=tot A f+tot B f := by
  induction A with
  | nil => simp [SorrelSum.empty,Rat.zero_add]
  | cons i A ih =>
    rw [List.cons_append,SorrelSum.cons,ih,SorrelSum.cons,Rat.add_assoc]

theorem reindex (A : List α) (f : α → β) (g : β → Rat) :
    tot (A.map f) g=tot A (fun x => g (f x)) := by
  unfold tot
  rw [List.map_map]
  rfl

theorem flat (A : List α) (f : α → List β) (g : β → Rat) :
    tot (A.flatMap f) g=tot A (fun x => tot (f x) g) := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    rw [List.flatMap_cons,join,ih,SorrelSum.cons]

end Ternary.SorrelExchange
