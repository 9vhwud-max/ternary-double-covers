import Ternary.SorrelShapePairs

/-! A single paying occurrence. -/
namespace Ternary.SorrelFourthBound
open Cycle Lift
set_option maxHeartbeats 13920000
set_option maxRecDepth 13926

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
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
variable [DecidableEq ι]
theorem one (d : L.Nodup) {F : ι → Rat} (p : 0≤a) (s : ∀ x∈L, F x≤a)
    (u : ∀ x∈L, ∀ y∈L, F x≠0 → F y≠0 → x=y) : tot L F≤a := by
  by_cases m : ∃ x∈L, F x≠0
  · obtain ⟨x,t,v⟩ := m
    have h : tot L F=F x := by
      rw [←SorrelSum.single d t F]
      apply SorrelSum.same
      intro y k
      by_cases e : y=x
      · exact (ite_eq_left e).symm
      rw [ite_eq_right e]
      exact Classical.byContradiction fun w => e (u y k x t w v)
    rw [h]
    exact s x t
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  · exact p
  exact fun y t => Classical.byContradiction fun v => m ⟨y,t,v⟩

end Ternary.SorrelFourthBound
