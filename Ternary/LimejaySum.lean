import Ternary.IcejayLocal

/-! Each box costs the same total, even with different local menus. -/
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

theorem one_box (A : Book d) (b : Box d) :
    over (n:=d) (fun r => value Query.hi A r b)=volume A := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [value,scale_out,ih]
    have t := A.1.cost b.1
    simp only [four] at t
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,t,volume]

theorem total_high (A : Book d) (L : List (Box d)) :
    over (charge L Query.hi A)=volume A*L.length := by
  induction L with
  | nil => exact no_cost.trans (Nat.mul_zero _).symm
  | cons b L ih =>
    have t : charge (b::L) Query.hi A =
        fun r => value Query.hi A r b + charge L Query.hi A r := rfl
    rw [t,together,one_box,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem total_quiet (A : Book d) :
    over (quiet A)=volume A := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [quiet,scale_out,ih]
    have t := A.1.quiet_sum
    simp only [four] at t
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,t,volume]

theorem total_level (A : Book d) :
    over (level A)=volume A*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [level,scale_out,ih]
    have t := A.1.mass_sum
    simp only [four] at t
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,t,volume,Nat.pow_succ]
    grind

end Ternary.Limejay
