import Ternary.SapphireflyCharge

/-! At most one active class and no regular revenue force a positive two. -/
namespace Ternary.Leaftosser
open Lower Chart
set_option maxHeartbeats 5010000
set_option maxRecDepth 5016

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly

theorem no_net (A : List (Fan d)) (h : total A (onrow L r m) = 0) :
    zsum A (net L r m) = 0 := by
  induction A with
  | nil => rfl
  | cons D A ih =>
    rw [total_cons] at h
    have hu : ¬Appears L r m D := by
      intro e
      rw [onrow,ite_eq_left e] at h
      omega
    rw [zsum_cons,absent hu,ih (by omega),Int.zero_add]

theorem singleton_net (A : List (Fan d)) (h : total A (onrow L r m) ≤ 1)
    {w : Int} (hw : w ≠ 0) (hu : zsum A (net L r m) = w) :
    1 ≤ total A (signAt w L r m) := by
  induction A with
  | nil => exact False.elim (hw hu.symm)
  | cons D A ih =>
    rw [total_cons] at h ⊢
    rw [zsum_cons] at hu
    by_cases e : Appears L r m D
    · rw [onrow,ite_eq_left e] at h
      rw [no_net A (L:=L) (r:=r) (m:=m) (by omega),Int.add_zero] at hu
      rw [signAt,ite_eq_left hu]
      omega
    rw [absent e,Int.zero_add] at hu
    have := ih (by omega) hu
    omega

theorem no_regular (h : Covers L) (he : weight L r m ≤ 1)
    (hc : headcount L r m = 0) : countAt 2 L r m = 1 ∧ countAt (-2) L r m = 0 := by
  have ht := balance_sheet h r m
  rw [regular_nil hc,Int.natCast_zero,Int.zero_add] at ht
  have hp : 1 ≤ countAt 2 L r m := singleton_net _ he (by decide) ht
  have := count_cap L r m
  omega

end Ternary.Leaftosser
