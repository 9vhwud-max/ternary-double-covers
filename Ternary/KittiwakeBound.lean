import Ternary.KittiwakeRaise

/-! Two source tests and a common obstruction for all remaining violations. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


theorem rate_d (d : Nat) : Rate d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact certified p h (by trivial)
  | succ d ih => exact step ih

/-- Either of two source tests on the rich coordinates suffices. -/
theorem filled (p : FlareCut.Balanced A) (s : Permits A M) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length :=
  rate_d d _ _ p s h

theorem mixed (h : Mixed A M) (s : Permits A M) :
    2^d+live A ≤ A.length+M.length :=
  filled (fun x => by have := h x;omega) s (Quartz.fills h)

theorem strict (h : Double A) (s : Permits A []) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed y s
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

/-- On this one set, every rich source family resists a cover by
two rectangles, even if their projections have many common symbols. -/
def Obstructs (A M : List (Box d)) (S : Fin d → Prop) :=
  (∃ i, S i) ∧ (∀ j, S j → Rich A j) ∧ ∀ i, S i → ¬ Two A M S i

theorem obstruction (b : ¬Permits A M) : ∃ S, Obstructs A M S := by
  apply Classical.byContradiction;intro no
  apply b;left
  intro S r e
  apply Classical.byContradiction;intro t
  exact no ⟨S,e,r,fun i y a => t ⟨i,y,a⟩⟩

theorem necessary (h : Double A) (a : A.length ≤ 2^d) :
    (∃ S, Obstructs A [] S) ∧ ∀ f, ¬OrderOK A [] (Rich A) f := by
  have b : ¬Permits A [] := fun g => Nat.not_lt_of_ge a (strict h g)
  exact ⟨obstruction b,fun f v => b (.inr ⟨f,v⟩)⟩

end Ternary.Kittiwake
