import Ternary.IcejayPoint

/-! Divisibility and the contribution from all-frozen tests. -/
namespace Ternary.Icejay
open Cycle Lift
set_option maxHeartbeats 7300000
set_option maxRecDepth 7306

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Mistjay

theorem local_bound {A : Book d} {r : Chart d} {P : Family d} (h : Local A r P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    level A r+(k-1)*quiet A r ≤ charge L Query.hi A r := by
  have t := reflection h u c
  rcases quiet_case A r with z|⟨z,w⟩
  · rw [z,Nat.mul_zero,Nat.add_zero]
    by_cases p : 0<level A r
    · have v : level A r ∣ charge L Query.hi A r + charge L Query.lo A r := by
        rw [t,Nat.mul_comm]
        exact Nat.dvd_mul_right _ _
      exact Nat.le_of_dvd (high_sum A r L p (by rw [c]; exact hk))
        ((Nat.dvd_add_iff_left (low_sum A r L)).mpr v)
    omega
  have m : charge L Query.hi A r=charge L Query.lo A r := by
    unfold charge
    rw [show value Query.hi A r=value Query.lo A r from funext w]
  rw [z,Nat.sub_mul,Nat.one_mul]
  have r' := Nat.mul_le_mul_right (level A r) hk
  rw [Nat.one_mul] at r'
  rw [Nat.mul_assoc] at t
  omega

end Ternary.Icejay
