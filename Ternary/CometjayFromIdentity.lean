import Ternary.MosslarkGlobal

/-! One-query inequality using just the aggregate identity. -/
namespace Ternary.Cometjay
open Cycle Lift
set_option maxHeartbeats 7450000
set_option maxRecDepth 7456

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay
open Reedfin
open Dawnjay (Local Edge sidePair)
open Icejay (quiet_case high_sum low_sum)
open Limejay (total_level total_high total_quiet)
open Thistlejay (order together scale_out)

theorem at_query {A : Book d} {r : Chart d} {L : List (Box d)}
    (hk : 1≤k) (c : ∀ x, tally L x=k)
    (t : charge L Query.hi A r+charge L Query.lo A r=2*k*level A r) :
    level A r+(k-1)*quiet A r ≤ charge L Query.hi A r := by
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

end Ternary.Cometjay
