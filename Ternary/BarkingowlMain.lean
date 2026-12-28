import Ternary.BarkingowlRich

/-! Strictness for a terminal four below any number of ordered triples. -/
namespace Ternary.Barkingowl
open Lower Chart
set_option maxHeartbeats 2910000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
open Fishowl
theorem every (d : Nat) : Goal d := by
  induction d with
  | zero =>
    intro A M p h _
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih => exact lift_goal ih

theorem ordered (p : FlareCut.Balanced A) (h : Fills A M) (w : Scheme A (Rich A)) :
    2^d+live A ≤ A.length+M.length := every d A M p h w

theorem mixed (h : Mixed A M) (w : Scheme A (Rich A)) :
    2^d+live A ≤ A.length+M.length :=
  ordered (fun x => by have := h x;omega) (Quartz.fills h) w

theorem strict (h : Double A) (w : Scheme A (Rich A)) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed y w
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

end Ternary.Barkingowl
