import Ternary.SorrelTruncateRestrict

/-! Retaining separation while removing an excluded axis. -/
namespace Ternary.SorrelTruncate
open Cycle Lift
set_option maxHeartbeats 14160000
set_option maxRecDepth 14166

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
open SorrelTravel (Pay tri)
def avoid (w : Code ι α) (i : α) (t : Letter) (x : ι) :=
  decide (t≠w x i)

omit [DecidableEq ι] in
theorem cut (h : Sep (I++i::J) w L) (t : Letter) :
    Sep (I++J) w (L.filter (avoid w i t)) := by
  intro x a y b z c l r s
  simp only [List.mem_filter,avoid,decide_eq_true_eq] at a b c
  obtain ⟨j,m,u⟩ := h _ a.1 _ b.1 _ c.1 l r s
  rw [List.mem_append,List.mem_cons] at m
  rcases m with k|k|k
  · exact ⟨j,List.mem_append.mpr (Or.inl k),u⟩
  · subst j; exact False.elim (TraceCross.noThird a.2 b.2 c.2 u)
  exact ⟨j,List.mem_append.mpr (Or.inr k),u⟩

omit [DecidableEq ι] in
theorem move (h : Sep (I++i::J) w L) : Sep ((i::I)++J) w L := by
  apply SorrelTags.extend h
  intro j k
  simp only [List.mem_append,List.mem_cons] at k ⊢
  grind

end Ternary.SorrelTruncate
