import Ternary.StiltTail

/-! Equality collects a second exact bill. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora
variable {B : List (Box 5)}
variable {b c j p K : Nat} {x y z : Z → Nat} {u v w : Z}

theorem Sheet.seven_cap (f : Sheet 7 7 7 p K x y z) : 3≤K ∧ (K=3 → p=3) := by
  have r := f.room
  by_cases s : 4≤K
  · omega
  by_cases h : 3≤p
  · omega
  have a (v) : x v=6 ∨ (x v=4 ∧ 8≤z v) := by
    have c := f.cap v
    have t := f.get v
    have := t.narrow
    have := t.even
    omega
  have := a 0; have := a 1; have := a 2; have := f.xs; have := f.zs; omega

theorem Sheet.seven (f : Sheet 7 7 j p K x y z)
    (a : j≤7) (t : j≠6) (o : j≠1) :
    10≤j+K ∧ (j+K=10 → p+j=1+9*(if j=0 then 0 else 1)) := by
  by_cases v : j=7
  · subst j; have := f.seven_cap; simp; omega
  have r := f.low (by omega)
  refine ⟨by omega,fun e => ?_⟩
  rcases show j=0 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega with rfl|rfl|rfl|rfl|rfl
  · have := (f.zero.2.2 (by omega)).1; simp; omega
  · have := f.at_two (by omega); omega
  · have := f.at_three (by omega); simp; omega
  · have := f.at_four (by omega); simp; omega
  · have := f.at_five (by omega); simp; omega

end Ternary.Stilt
