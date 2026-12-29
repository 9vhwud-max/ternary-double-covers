import Ternary.BlossomheadSheet

/-! A full matching of the pooled coefficients of size two. -/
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

/-- An active set of free directions is counted once, even at net zero. -/
noncomputable def onrow (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  if Appears L r m D then 1 else 0

noncomputable def signAt (w : Int) (L : List (Item d)) (r : Point d)
    (m : Word Bool d) (D : Fan d) : Nat := if net L r m D = w then 1 else 0

noncomputable def weight (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total (fans r L) (onrow L r m)

noncomputable def countAt (w : Int) (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total (fans r L) (signAt w L r m)

theorem meet (D : Fan d) (L : List (Item d)) (r : Point d) (m : Word Bool d) :
    signAt 2 L r m D + signAt (-2) L r m D ≤ onrow L r m D := by
  by_cases e : Appears L r m D
  · rw [onrow,ite_eq_left e]
    unfold signAt
    split <;> split <;> omega
  simp [signAt,onrow,e,absent e]

theorem count_cap (L : List (Item d)) (r : Point d) (m : Word Bool d) :
    countAt 2 L r m + countAt (-2) L r m ≤ weight L r m := by
  unfold countAt weight
  generalize fans r L = A
  induction A with
  | nil => exact Nat.le_refl 0
  | cons D A ih =>
    simp only [total_cons]
    have := meet D L r m
    omega

theorem matched (hD : D ∈ fans r L) :
    maskSum d (fun m => signAt 2 L r m D) =
      maskSum d (fun m => signAt (-2) L r m D) := by
  obtain ⟨i,hi⟩ := fan_free hD
  rw [← mirror (fun m => signAt 2 L r m D) i]
  apply congrArg (maskSum d)
  funext m
  unfold signAt
  rw [net_flip hi]
  split <;> split <;> omega

theorem balanced (L : List (Item d)) (r : Point d) :
    maskSum d (countAt 2 L r) = maskSum d (countAt (-2) L r) := by
  suffices ∀ A : List (Fan d), (∀ D ∈ A, D ∈ fans r L) →
      maskSum d (fun m => total A (signAt 2 L r m)) =
      maskSum d (fun m => total A (signAt (-2) L r m)) from
    this _ (fun _ h => h)
  intro A h
  induction A with
  | nil => rfl
  | cons D A ih =>
    simp only [total_cons,mask_add]
    rw [matched (h D (by simp)),ih (fun u hu => h u (by simp [hu]))]

end Ternary.Eagleowl
