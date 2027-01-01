import Ternary.AsphodelLoseLevels

/-! Fourth, second and third powers of one integer scale. -/
namespace Ternary.AsphodelReceipt
open Cycle Lift
set_option maxHeartbeats 15970000
set_option maxRecDepth 15976

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
def radius (r t : Nat) := r^4*t
def tol (d t r : Nat) := 16*r^2*raise (t^3) (d^2)
def slope (d t r : Nat) := 24*r^3*raise (t^2) d
def goal (r t M : Nat) := r^3*t^2*M

theorem positive_rates (d t : Nat) (hr : 0<r) : 0<tol d t r ∧ 0<slope d t r :=
  ⟨Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr)) (Nat.succ_pos _),
   Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr)) (Nat.succ_pos _)⟩

theorem positive_radius (hr : 0<r) (ht : 0<t) : 0<radius r t :=
  Nat.mul_pos (Nat.pow_pos hr) ht

end Ternary.AsphodelReceipt
