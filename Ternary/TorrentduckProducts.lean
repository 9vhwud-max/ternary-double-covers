import Ternary.TorrentduckKernel

/-! A dot-product test for leakage from an isolated component. -/
namespace Ternary.Torrentduck
open Lower Chart
set_option maxHeartbeats 3730000
set_option maxRecDepth 4096

open scoped Classical
variable {α β : Type}
variable {V : List α} {W : List β}
def dot (V : List α) (f g : α → Int) := (V.map (fun x => f x*g x)).sum

theorem dot_zero {f g : α → Int} (p : ∀ x, f x*g x=0) : dot V f g=0 := by
  induction V with
  | nil => rfl
  | cons a V ih => simp [dot,p] at ih ⊢;exact ih

theorem dot_at {f g : α → Int} (p : ∀ x, 0≤f x*g x) (V : List α) :
    0≤dot V f g ∧ (dot V f g=0 → ∀ x∈V, f x*g x=0) := by
  induction V with
  | nil => simp [dot]
  | cons x V ih =>
    have := p x
    have e : dot (x::V) f g=f x*g x+dot V f g := by simp [dot]
    refine ⟨by omega,?_⟩
    intro a y m
    rcases List.mem_cons.mp m with rfl|b
    · omega
    exact ih.2 (by omega) y b

theorem vanished {f g : α → Int} (p : ∀ x, f x=0 ∨ f x=g x ∨ g x=0)
    (a : dot V f (fun x => f x-g x)=0) {x : α} (y : x∈V) (z : g x=0) : f x=0 := by
  have u (t : α) : 0≤f t*(f t-g t) := by
    rcases p t with v|v|v
    · simp [v]
    · simp [v]
    rw [v,Int.sub_zero]
    by_cases h : 0≤f t
    · exact Int.mul_nonneg h h
    have n : 0≤ -f t := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg n n
  have e := (dot_at (g:=fun t => f t-g t) (f:=f) u V).2 a x y
  rw [z,Int.sub_zero] at e
  exact Classical.byContradiction fun h => Int.mul_ne_zero h h e

end Ternary.Torrentduck
