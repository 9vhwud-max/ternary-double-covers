import Ternary.CreeperBuy

/-! A strict lower bound with arbitrarily many four-vertex pressure components. -/
namespace Ternary.Creeper
open Lower Chart
set_option maxHeartbeats 3050000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
theorem all (d : Nat) : Full d := by
  induction d with
  | zero =>
    intro A M p h _
    exact (Monal.pure p (fun i => Fin.elim0 i)).plain _ _ (by decide) (fills_zero h)
  | succ d ih => exact step ih

theorem sufficient (p : FlareCut.Balanced A) (h : Fills A M) (w : Admissible A (Core A 3)) :
    2^d+live A ≤ A.length+M.length := all d A M p h w

theorem filled (p : FlareCut.Balanced A) (h : Fills A M) (w : Width A (Core A 3) 4) :
    2^d+live A ≤ A.length+M.length := sufficient p h (through_four w)

theorem mixed (h : Mixed A M) (w : Width A (Core A 3) 4) :
    2^d+live A ≤ A.length+M.length :=
  filled (fun x => by have := h x;omega) (Quartz.fills h) w

theorem strict (h : Double A) (w : Width A (Core A 3) 4) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed y w
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

end Ternary.Creeper
