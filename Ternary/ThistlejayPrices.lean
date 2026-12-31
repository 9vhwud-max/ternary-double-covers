import Ternary.ThistlejaySum

/-! Total level and the missing coordinate bonus. -/
namespace Ternary.Thistlejay
open Cycle Lift
set_option maxHeartbeats 6970000
set_option maxRecDepth 6976

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay

def missing : {n : Nat} → Chart n → Nat
  | 0,_ => 0
  | _+1,A => missing A.2 + if A.1=none then 0 else 1

theorem total_scale : over (n:=d) scale=3^d*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [scale,scale_out,level,ih,Nat.pow_succ]
    grind

theorem total_bonus (A : Chart d) :
    over (bonus A) = 3^d*2^(missing A) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [bonus,scale_out,ih,missing]
    cases p : A.1 <;> simp [Nightjay.extra,level,Nat.pow_succ] <;> grind

theorem total_charge (A : Chart d) (L : List (Box d)) :
    over (charge L up A)=3^d*L.length := by
  induction L with
  | nil => exact no_cost.trans (Nat.mul_zero _).symm
  | cons b L ih =>
    have t : charge (b::L) up A =
        fun r => product up A r b + charge L up A r := by
      funext r
      rw [charge,List.map_cons,List.sum_cons,charge]
    rw [t,together,actual,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

end Ternary.Thistlejay
