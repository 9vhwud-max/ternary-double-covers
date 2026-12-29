import Ternary.EagleowlMatch

/-! Two active pools cannot both have absolute bid two without regular revenue. -/
namespace Ternary.Eagleowl
open Lower Chart
set_option maxHeartbeats 4990000
set_option maxRecDepth 4996

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}

theorem complete_signs (L : List (Item d)) (r : Point d) (m : Word Bool d)
    (A : List (Fan d))
    (he : total A (signAt 2 L r m) + total A (signAt (-2) L r m) = total A (onrow L r m)) :
    zsum A (net L r m) = 2 * (total A (signAt 2 L r m) : Int) -
      2 * (total A (signAt (-2) L r m) : Int) := by
  induction A with
  | nil => rfl
  | cons D A ih =>
    simp only [zsum_cons,total_cons] at he ⊢
    have h := meet D L r m
    have hg : total A (signAt 2 L r m) + total A (signAt (-2) L r m) ≤ total A (onrow L r m) := by
      clear ih he
      induction A with
      | nil => exact Nat.le_refl 0
      | cons E A it =>
        simp only [total_cons]
        have := meet E L r m
        omega
    have hx := ih (by omega)
    have t : signAt 2 L r m D + signAt (-2) L r m D = onrow L r m D := by omega
    have hw : net L r m D = 2 * (signAt 2 L r m D : Int) - 2 * (signAt (-2) L r m D : Int) := by
      by_cases hc : Appears L r m D
      · rw [onrow,ite_eq_left hc] at t
        unfold signAt at t ⊢
        by_cases u : net L r m D = 2
        · simp [u]
        by_cases v : net L r m D = -2
        · simp [v]
        simp [u,v] at t
      simp [absent hc,signAt]
    omega

theorem regular_nil (hc : headcount L r m = 0) : revenue L r m = 0 := nick_zero hc

theorem parity_two (h : Covers L) (he : weight L r m = 2)
    (hc : headcount L r m = 0) : countAt 2 L r m + countAt (-2) L r m ≤ 1 := by
  have hx := count_cap L r m
  by_cases hw : countAt 2 L r m + countAt (-2) L r m = weight L r m
  · have hn := balance_sheet h r m
    rw [regular_nil hc,complete_signs L r m (fans r L) hw] at hn
    unfold countAt at *
    omega
  omega

end Ternary.Eagleowl
