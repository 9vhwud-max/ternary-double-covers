import Ternary.SapphireflyRival

/-! A local interference charge independent of the sizes of the bids. -/
namespace Ternary.Sapphirefly
open Lower Chart
set_option maxHeartbeats 5000000
set_option maxRecDepth 5006

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl

noncomputable def receive (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  if net L r m D = 2 ∧ Rival L r m D then 1 else 0

noncomputable def receivers (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total (fans r L) (receive L r m)

theorem receivers_cap (L : List (Item d)) (r : Point d) (m : Word Bool d) :
    receivers L r m ≤ countAt 2 L r m := by
  unfold receivers countAt
  generalize fans r L = A
  induction A with
  | nil => exact Nat.le_refl 0
  | cons D A ih =>
    rw [total_cons,total_cons,receive,signAt]
    split <;> split <;> omega

theorem no_receivers (he : weight L r m ≤ 1) : receivers L r m = 0 := by
  have h (U : Fan d) : receive L r m U = 0 := by
    rw [receive,ite_eq_right]
    intro ht
    have := rivals_meet ht.1 ht.2
    omega
  rw [receivers,funext h]
  generalize fans r L = A
  induction A with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,ih]

def short (e p q c t u : Nat) : Nat :=
  if 2 ≤ e then 1 + q + 2*u - (c + p + t) else 0

noncomputable def tollAt (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  short (weight L r m) (countAt 2 L r m) (countAt (-2) L r m)
    (headcount L r m) (tickets L r m) (receivers L r m)

theorem toll_cap (h : Covers L) (r : Point d) (m : Word Bool d) :
    tollAt L r m ≤ 2*(weight L r m - 1) := by
  have hp := parity_two (r:=r) (m:=m) h
  have hc := count_cap L r m
  have hu := receivers_cap L r m
  unfold tollAt short
  split
  · by_cases e : weight L r m = 2
    · by_cases c : headcount L r m = 0
      · have := hp e c
        omega
      omega
    omega
  omega

theorem crowded (he : 2 ≤ weight L r m) :
    1 + countAt (-2) L r m + 2*receivers L r m ≤
    headcount L r m + countAt 2 L r m + tickets L r m + tollAt L r m := by
  rw [tollAt,short,ite_eq_left he]
  omega

end Ternary.Sapphirefly
