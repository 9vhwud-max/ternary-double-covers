import Ternary.SorrelTagsPhysical

/-! The four-valued sum tag. -/
namespace Ternary.SorrelPairs
open Cycle Lift
set_option maxHeartbeats 13800000
set_option maxRecDepth 13806

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
abbrev Slot := Option Letter

def label (a b : Letter) : Slot :=
  if a=b then none else some (TraceCross.pick a b a)

theorem symm : ∀ a b : Letter, label a b=label b a := by decide

theorem apart : ∀ a b c d : Letter,
    a≠b → a≠c → b≠c → label a b≠label c d := by decide

def word (I : List α) (w : Code ι α) (q : ι×ι) :=
  I.map fun i => label (w q.1 i) (w q.2 i)

theorem take (h : word I w q=word I w e) (i : α) (m : i∈I) :
    label (w q.1 i) (w q.2 i)=label (w e.1 i) (w e.2 i) := by
  induction I with
  | nil => cases m
  | cons j I ih =>
    have t := List.cons.inj h
    rcases List.mem_cons.mp m with rfl|b
    · exact t.1
    exact ih t.2 b

theorem swapWord (I : List α) (w : Code ι α) (q : ι×ι) :
    word I w q.swap=word I w q :=
  List.map_congr_left fun _ _ => symm _ _

end Ternary.SorrelPairs
