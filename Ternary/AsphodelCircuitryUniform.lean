import Ternary.AsphodelPatternDeficit

/-! A bound in terms of actual box count. -/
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
theorem uniform (g : Upright L) :
    27*(2*2^d-L.length)^3≤8*d^2*L.length^3 := by
  have b := budget_cube g
  rw [show mass L=2^d*L.length from pure_count L,
    show 4^d=2^d*2^d by rw [←Nat.mul_pow],
    show 2*(2^d*2^d)-2^d*L.length=2^d*(2*2^d-L.length) by
      rw [Nat.mul_sub];grind] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^3 from Nat.pow_pos (Nat.pow_pos (by decide)))
  grind

end Ternary.AsphodelCircuitry
