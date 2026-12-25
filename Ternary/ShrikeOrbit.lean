import Ternary.ShrikeTest
import Ternary.GrebeRise

/-! Lifting the new flag certificate with repeated directions. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube
variable {d : Nat}
namespace Check
open Gram (Feature directTerm crossTerm)
open Flag (evaluate allThree sum_three add_tr)
variable (b : Box d)

private theorem cube_walk (L : List (Box d)) (b : Box d) (i j k : Fin d) (P Q : Nat) :
    walk P Q b (evaluate L b i j k outlay) ≤ walk P Q b (evaluate L b i j k income) := by
  have h := walk_mono P Q b (fun c _ => Flag.orbit_check L b i j k outlay income vertices c)
  rw [average, average] at h
  omega

private theorem products (x : Nat) (y a c : Fin d → Nat) (rs : List Feature) :
    ps b (fun j => ps b fun k => crossTerm x (y j) (y k) (a j) (a k) (c j) (c k) rs) ≤
    ps b (fun j => ps b fun k => directTerm x (y j) (y k) (a j) (a k) (c j) (c k) rs) := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [crossTerm, directTerm, ps_plus, ps_left, ps_right]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Flag.square _ _)) ih

def direct (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  directTerm (x i) (x j) (x k) (y i j) (y i k) (y j i) (y k i) rows

def crossed (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  crossTerm (x i) (x j) (x k) (y i j) (y i k) (y j i) (y k i) rows

theorem flags (x : Fin d → Nat) (y : Fin d → Fin d → Nat) :
    tr b (allThree (crossed x y)) ≤ tr b (allThree (direct x y)) := by
  rw [sum_three, sum_three]
  apply Nat.mul_le_mul_left
  apply ps_mono
  intro i
  exact products b (x i) x (y i) (fun j => y j i) rows


theorem right_tr (x : Fin d → Nat) (R : Fin d → Fin d → Nat) :
    tr b (fun i j k => 892*(x i+x j+x k) + 1021*(R i j + R i k + R j k)) =
    3 * pairs b * (892*(pairs b * ps b x) + 1021*sq b R) := by
  simp only [tr,sq,ps_plus,ps_const,ps_left]; grind

theorem left_tr (x : Fin d → Nat) :
    tr b (fun i j k => 1500*(x i*x j + x i*x k + x j*x k)) =
    3 * pairs b * (1500*(ps b x)^2) := by
  simp only [tr,ps_plus,ps_const,ps_left,ps_right]; grind

theorem tr_mul (n : Nat) (f : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => n * f i j k) = n * tr b f := by simp only [tr,ps_left]

theorem orbit_all (L : List (Box d)) (P Q : Nat) :
    walk P Q b (fun c => tr b fun i j k => evaluate L b i j k outlay c) ≤
    walk P Q b (fun c => tr b fun i j k => evaluate L b i j k income c) := by
  simp only [tr,walk_ps]
  exact ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_walk L b i j k P Q)))

end Check

end Ternary.Shrike
