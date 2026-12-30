import Ternary.OrangebreastSiblings

/-! A lower bound on total demand from child degrees. -/
namespace Ternary.Orangebreast
open Lower Chart
set_option maxHeartbeats 5960000
set_option maxRecDepth 5966

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer
open Goosefinch
open Lightwing
open Cloudfinch

noncomputable def clipped (L : List (Box d)) (R : Nat) (x : Window d) :=
  degree L x * (d*min R (degree L x))

theorem clipped_sum (L : List (Box d)) (R : Nat) :
    Brant.tally (clipped L R) ≤ demand L (3*R) := by
  have t := sumI_mono (line_lower L R)
  rw [←tally_axes (fun x k => floorPay L R k x),
      ←tally_axes (fun x k => childPay L (3*R) k x)] at t
  simp only [floorPay,childPay,axis_mul] at t
  exact t

theorem parabola (A R : Nat) : 4*R*A ≤ 4*A*min R A + R^2 := by
  by_cases h : R ≤ A
  · rw [Nat.min_eq_left h]
    grind
  rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
  have := sq_amgm R (2*A)
  grind

theorem clipped_floor (h : Double L) (R : Nat) (v : Window d) :
    8*d*R*degree L v ≤ 8*clipped L R v + d*R^2*countAt L v := by
  by_cases g : degree L v=0
  · rw [g,Nat.mul_zero]; exact Nat.zero_le _
  have t := Nat.mul_le_mul_left (d*R^2) (supported h v (Nat.pos_of_ne_zero g))
  have u := Nat.mul_le_mul_left (2*d) (parabola (degree L v) R)
  unfold clipped
  grind

theorem required (h : Double L) (R : Nat) :
    8*d*R*Brant.tally (degree L) ≤ 8*demand L (3*R) + d*R^2*mass L := by
  have t := census_mono 1 1 (clipped_floor h R)
  simp only [census_add,census_mul] at t
  exact Nat.le_trans t (Nat.add_le_add (Nat.mul_le_mul_left _ (clipped_sum L R)) (Nat.le_refl _))

theorem demand_floor (h : Double L) (R : Nat) :
    24*d*R*4^d ≤ 8*demand L (3*R) + (12*d*R+d*R^2)*mass L := by
  have t := Nat.mul_le_mul_left (4*d*R) (requests_total h)
  have u := required h R
  grind

end Ternary.Orangebreast
