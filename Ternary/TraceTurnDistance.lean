import Ternary.TraceTurnCounting

/-! A shared letter strictly decreases Hamming distance. -/
namespace Ternary.TraceTurn
open Cycle Lift
set_option maxHeartbeats 10140000
set_option maxRecDepth 10146

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
noncomputable def count (P : Fin n → Prop) := cost P (List.finRange n)

theorem strict {P Q : Fin n → Prop} (h : ∀ i, P i → Q i)
    (p : ¬P t) (q : Q t) : count P<count Q :=
  drop h p q (List.mem_finRange t)

noncomputable def dist (x y : Pt n) := count fun i => x i≠y i

theorem closer (m : x t≠y t) (a : Fin 3) :
    dist (TraceLine.set x t a) (TraceLine.set y t a)<dist x y := by
  unfold dist
  refine strict (t:=t) ?_ ?_ m
  · intro i h
    by_cases w : i=t
    · subst i; simp at h
    rw [there w,there w] at h
    exact h
  simp

theorem toward (m : x t≠y t) :
    dist (TraceLine.set x t (y t)) y<dist x y := by
  simpa only [TraceLine.stay] using closer m (y t)

end Ternary.TraceTurn
