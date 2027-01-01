import Ternary.SorrelPanelWeights

/-! A three-word obstruction on one panel. -/
namespace Ternary.SorrelPanel
open Cycle Lift
set_option maxHeartbeats 13930000
set_option maxRecDepth 13936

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
theorem nonneg (h : half≤a) (x t : Letter) : 0≤tax a x t := by
  unfold tax
  split
  · exact (Rat.le_iff_sub_nonneg _ _).mp h
  exact positive

theorem allowed (h : half≤a) (x y t : Letter) :
    0≤exempt a x y t ∧ exempt a x y t≤tax a x t := by
  have p := nonneg h x t
  unfold exempt
  split <;> grind

theorem banned {x y t : Letter} (u : exempt a x y t≠0) : t≠y :=
  fun v => u (ite_eq_left v)

def test (a : Rat) (v : α → Letter) (w : Code ι α) (x : ι) (i : α) :=
  exempt a (v i) (w x i)

theorem stop (h : Sep I w L) (r : Rat) (v : α → Letter)
    {D : List Letter} (l : D.length=I.length)
    (j : x∈L) (k : y∈L) (m : z∈L) (jx : x≠y) (kx : x≠z) (mx : y≠z)
    (u : across (test r v w x) I D≠0)
    (b : across (test r v w y) I D≠0)
    (c : across (test r v w z) I D≠0) : False := by
  obtain ⟨i,t,g⟩ := h _ j _ k _ m jx kx mx
  obtain ⟨_,e,f,d⟩ := meeting l u b c t
  exact TraceCross.noThird (banned e) (banned f) (banned d) g

end Ternary.SorrelPanel
