import Ternary.DustjayBalance

/-! The avoiding endpoint integrates the original coverage equation. -/
namespace Ternary.Cloudjay
open Cycle Lift
set_option maxHeartbeats 7220000
set_option maxRecDepth 7226

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay

def leaving (e : Colors d) : Weights d := fun i => Amberjay.skip (e i)

theorem all_twos : mulAll (n:=d) (fun _ => 2)=(2:Int)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mulAll]
    change 2*mulAll (n:=d) (fun _ => 2)=(2:Int)^(d+1)
    rw [ih,Int.pow_succ,Int.mul_comm]

theorem leave_mass (e : Colors d) : Emberjay.mass (tensor (leaving e))=(2:Int)^d := by
  rw [factor_mass]
  simp only [leaving,skip_total,all_twos]

theorem leave_box (e : Colors d) (b : Box d) :
    Emberjay.act (tensor (leaving e)) b=(ticket e b (endBit d false) : Int) := by
  rw [factor_act,integral]
  apply congrArg mulAll
  funext i
  exact skip_use _ _

theorem leave_list (e : Colors d) (L : List (Box d)) :
    (L.map (Emberjay.act (tensor (leaving e)))).sum=(pool L e (endBit d false) : Int) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,leave_box,ih,pool_cons,Int.natCast_add]

theorem start_value (e : Colors d) {L : List (Box d)} (h : ∀ x, tally L x=k) :
    pool L e (endBit d false)=k*2^d := by
  have p := Emberjay.constant (tensor (leaving e)) h
  rw [leave_mass,leave_list] at p
  exact Int.ofNat_inj.mp (by simpa using p)

end Ternary.Cloudjay
