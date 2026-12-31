import Ternary.LimejaySum

/-! A strict double-cover inequality for any compatible collection of tests. -/
namespace Ternary.Limejay
open Cycle Lift
set_option maxHeartbeats 7310000
set_option maxRecDepth 7316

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
open Icejay
open Thistlejay (over together scale_out no_cost order)

def Fits (A : Book d) (P : Family d) := ∀ r, Local A r P

theorem lower {A : Book d} {P : Family d} (h : Fits A P)
    {L : List (Box d)} (u : ∀ b∈L, P b) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    2^d+(k-1)≤L.length := by
  have t := order (fun r => level A r+(k-1)*quiet A r) (charge L Query.hi A)
    (fun r => local_bound (h r) u hk c)
  rw [together,total_level,scale_out,total_quiet,total_high,Nat.mul_comm (k-1),←Nat.mul_add] at t
  exact Nat.le_of_mul_le_mul_left t (positive A)

theorem strict {A : Book d} {L : List (Box d)}
    (p : Fits A (fun b => b∈L)) (h : Double L) : 2^d<L.length := by
  have t := lower p (fun _ t => t) (by decide : 1≤2) h
  omega

end Ternary.Limejay
