import Ternary.NightjayDivisibility

/-! A positive divisible charge and the exact extra term. -/
namespace Ternary.Nightjay
open Cycle Lift
set_option maxHeartbeats 6960000
set_option maxRecDepth 6966

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark

theorem aggregated (A r : Chart d) (L : List (Box d)) :
    (scale r ∣ charge L down A r) ∧
    (charge L up A r=0 → charge L down A r=0) := by
  unfold charge
  induction L with
  | nil => exact ⟨Nat.dvd_zero _,fun _ => rfl⟩
  | cons b L ih =>
    simp only [List.map_cons,List.sum_cons]
    refine ⟨Nat.dvd_add (down_multiple _ _ _) ih.1,?_⟩
    intro h
    rw [down_zero A r b (by omega),ih.2 (by omega)]

theorem from_identity (A r : Chart d) (L : List (Box d)) (hk : 1≤k)
    (h : charge L up A r+charge L down A r=2*k*scale r) :
    scale r+(k-1)*bonus A r ≤ charge L up A r := by
  rcases quiet A r with e|⟨e,z⟩
  · rw [e,Nat.mul_zero,Nat.add_zero]
    obtain ⟨v,u⟩ := aggregated A r L
    have f : scale r ∣ charge L up A r+charge L down A r := by
      rw [h,Nat.mul_comm]
      exact Nat.dvd_mul_right _ _
    have p : 0<2*k*scale r := Nat.mul_pos (by omega) (factor _)
    apply Nat.le_of_dvd (by omega)
    exact (Nat.dvd_add_iff_left v).mpr f
  have w : charge L up A r=charge L down A r := by
    unfold charge
    rw [show product up A r=product down A r from funext z]
  rw [e,Nat.sub_mul,Nat.one_mul]
  have p := Nat.mul_le_mul_right (scale r) hk
  rw [Nat.one_mul] at p
  rw [Nat.mul_assoc] at h
  omega

theorem priced (A r : Chart d) (P : Family d) (h : Admissible A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    scale r+(k-1)*bonus A r ≤ charge L up A r :=
  from_identity A r L hk (reflect A r P h u c)

end Ternary.Nightjay
