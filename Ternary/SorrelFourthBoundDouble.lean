import Ternary.SorrelFourthBoundSingle

/-! Two paying occurrences suffice. -/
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
theorem two (d : L.Nodup) {F : ι → Rat} (p : 0≤a) (s : ∀ x∈L, F x≤a)
    (u : ∀ x∈L, ∀ y∈L, ∀ z∈L, x≠y → x≠z → y≠z →
      F x≠0 → F y≠0 → F z≠0 → False) : tot L F≤2*a := by
  by_cases m : ∃ x∈L, F x≠0
  · obtain ⟨x,t,v⟩ := m
    let g y := if y=x then 0 else F y
    have h : tot L F=F x+tot L g := by
      rw [←SorrelSum.single d t F,←SorrelSum.plus]
      apply SorrelSum.same
      intro y _
      unfold g
      split <;> simp only [Rat.zero_add,Rat.add_zero]
    have b : tot L g≤a := by
      apply one d p
      · intro y l; unfold g; split; exact p; exact s y l
      intro y j z k b c
      have r : y≠x := fun e => b (ite_eq_left e)
      have l : z≠x := fun e => c (ite_eq_left e)
      rw [show g y=F y from ite_eq_right r] at b
      rw [show g z=F z from ite_eq_right l] at c
      exact Classical.byContradiction fun w => u x t y j z k (Ne.symm r) (Ne.symm l) w v b c
    rw [h,show 2*a=a+a by grind]
    exact addLe (s x t) b
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  · exact Rat.mul_nonneg (by decide) p
  exact fun y t => Classical.byContradiction fun v => m ⟨y,t,v⟩

end Ternary.SorrelFourthBound
