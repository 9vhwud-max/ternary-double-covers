import Ternary.KokakoBalance
import Ternary.Verified

/-! The low ranks at cost thirty-three and a first five-dimensional surplus bound. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

/-- At the first price above the floor, no full mask forces a point mask. -/
theorem low (h : Mixed A U) (n : A.length+U.length=33) (z : C U 5=0) :
    C A 0=0 ∧ 0<C U 0 ∧
    (C A 1=0 ∨ C A 1=2) ∧ C A 2≤5 ∧
    (C A 1=2 → C A 2≤1 ∧ C U 3≤2) := by
  have i := plus h
  have t := triangle h
  have c := congruence h
  have r : C A 0=0 := by omega
  have x := no_single h r
  omega

theorem slope (h : Mixed A U) :
    25*32 + A.length ≤ 25*(A.length+U.length) := by
  have q := Ternary.five_exact.2 _ (expand h)
  simp only [List.length_append] at q
  have := tight h
  omega

end Ternary.Kokako
