import Ternary.SorrelTransferLift

/-! An evaluation point for each coefficient. -/
namespace Ternary.SorrelOrigin
open Cycle Lift
set_option maxHeartbeats 14430000
set_option maxRecDepth 14436

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
def weight (k : Rat) (n : Nat) (v : Bitset) := (k^4)^deg v*(k^n)⁻¹

theorem positive (p : 0<k) (n : Nat) (v : Bitset) : 0<weight k n v :=
  Rat.mul_pos (Rat.pow_pos (Rat.pow_pos p)) (Rat.inv_pos.mpr (Rat.pow_pos p))

theorem shift (k : Rat) (n : Nat) : weight k n (emptySet n)=(k^n)⁻¹ := by
  rw [weight,SorrelCorner.degree,Rat.pow_zero,Rat.one_mul]

theorem anchor (h : 8≤k^n) (p : 0<k) (s : 1≤R) :
    half ≤ pass R R (weight k n (emptySet n)) := by
  apply SorrelSample.high (Rat.le_of_lt (positive p _ _)) _ s
  rw [shift]
  have v := invDown (by decide : (0:Rat)<8) h
  rw [show (8:Rat)⁻¹=1/8 by decide +kernel] at v
  exact v

end Ternary.SorrelOrigin
