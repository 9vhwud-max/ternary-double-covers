import Ternary.AsphodelCircuitryUniform

/-! A denominator of order dimension to the two thirds. -/
namespace Ternary.AsphodelCircuitry
open Cycle Lift
set_option maxHeartbeats 16860000
set_option maxRecDepth 16866

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
open AsphodelGuard
open AsphodelMatrix
open AsphodelInterlock
variable {M X P Q W t : Nat}
open AsphodelArray
open AsphodelPattern
theorem two_thirds (g : Upright L) (hd : 0<d) :
    8^d≤d^2*L.length^3 := by
  rw [show 8^d=(2^d)^3 by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
  by_cases m : 2^d≤L.length
  · have e := Nat.pow_le_pow_left m 3
    have b := Nat.mul_le_mul_right (L.length^3) (show 1≤d^2 from Nat.pow_pos hd)
    omega
  have e := Nat.pow_le_pow_left (show 2^d≤2*2^d-L.length by omega) 3
  have t := uniform g
  rw [Nat.mul_assoc 8] at t
  omega

end Ternary.AsphodelCircuitry
