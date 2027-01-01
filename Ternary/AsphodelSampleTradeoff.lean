import Ternary.AsphodelSampleSample

/-! The finite fourth-root and fifth-power tradeoff. -/
namespace Ternary.AsphodelSample
open Cycle Lift
set_option maxHeartbeats 16170000
set_option maxRecDepth 16176

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
open AsphodelBundle
open AsphodelLayer
open AsphodelVolume
open AsphodelReach
open AsphodelLine
open AsphodelLocal
open AsphodelPrice
open AsphodelBudget
open AsphodelSide
open AsphodelIndex
open AsphodelRadius
/-- Each fifth power saved on the heavy fraction buys one unit until the fourth root. -/
theorem tradeoff (h : Double L) (hq : 0<q) (e : q^4≤d) (b : q^5*haze L≤mass L) :
    q*2^d ≤ 26000*d*L.length := by
  have f := Nat.pow_le_pow_right hq (by decide : 1≤4)
  rw [Nat.pow_one] at f
  obtain ⟨a,c⟩ := AsphodelLose.bracket d q hq (Nat.le_trans f e)
  have u := convert h hq e b (show 0<AsphodelLose.raise d q from Nat.succ_pos _) a
  have p := Nat.mul_le_mul_left q u
  have g := Nat.mul_le_mul_right L.length c
  grind

end Ternary.AsphodelSample
