import Ternary.ThistlejayPrices

/-! Integrate the reflection prices for a strict arbitrary-dimensional bound. -/
namespace Ternary.Archwing
open Cycle Lift
set_option maxHeartbeats 6980000
set_option maxRecDepth 6986

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay

theorem combine (A : Chart d) (L : List (Box d))
    (h : ∀ r, scale r+(k-1)*bonus A r ≤ charge L up A r) :
    2^d + (k-1)*2^(missing A) ≤ L.length := by
  have s := order (fun r => scale r+(k-1)*bonus A r) (charge L up A) h
  rw [together,total_scale,scale_out,total_bonus,total_charge] at s
  have t : 0<3^d := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ t
  rw [Nat.mul_add,Nat.mul_left_comm (3^d) (k-1)]
  exact s

/-- No symmetry or bound on the number of tag words. -/
theorem lower (A : Chart d) (P : Family d) (h : Admissible A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    2^d + (k-1)*2^(missing A) ≤ L.length :=
  combine A L (fun r => priced A r P h u hk c)

theorem twice (A : Chart d) (P : Family d) (h : Admissible A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (c : Double L) :
    2^d + 2^(missing A) ≤ L.length := by
  have j := lower A P h u (by decide : 1≤2) c
  simpa using j

theorem strict (A : Chart d) (P : Family d) (h : Admissible A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (c : Double L) :
    2^d < L.length := by
  have j := twice A P h u c
  have t : 0<2^(missing A) := Nat.pow_pos (by decide)
  omega

end Ternary.Archwing
