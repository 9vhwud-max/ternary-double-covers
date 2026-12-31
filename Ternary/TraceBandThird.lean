import Ternary.TraceBandThin

/-! Three distinct boxes separate somewhere; a new entrant must miss the old point. -/
namespace Ternary.TraceBand
open Cycle Lift
set_option maxHeartbeats 10170000
set_option maxRecDepth 10176

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
theorem existsCross (p : Thin w) (u : i≠j) (v : i≠k) (z : j≠k) :
    ∃ t, Apart (w i t) (w j t) (w k t) := by
  let x := TraceCross.joint (w i) (w j) (w k)
  have h : ¬Hit (w k) x := by
    intro r
    rcases p u (TraceCross.left _ _ _) (TraceCross.right _ _ _) r with a|a
    · exact v a.symm
    exact z a.symm
  apply Classical.byContradiction
  intro f
  apply h
  intro t e
  exact f ⟨t,(TraceCross.endAt _ _ _ t).mp e⟩

theorem atMost (p : Thin w) (u : i≠j) (a : Hit (w i) x) (b : Hit (w j) x)
    (m : k≠i) (s : k≠j) (q : Hit (w k) (TraceLine.set x t c)) :
    w k t=x t := by
  by_cases r : w k t=x t
  · exact r
  have y : Hit (w k) x := by
    intro o
    by_cases f : o=t
    · subst o; exact Ne.symm r
    have h := q o
    rw [there f] at h
    exact h
  exact absurd (locked p u a b y m) s

end Ternary.TraceBand
