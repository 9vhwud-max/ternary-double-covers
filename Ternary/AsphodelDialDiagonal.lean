import Ternary.AsphodelDialMove

/-! Retain the diagonal without any transport. -/
namespace Ternary.AsphodelDial
open Cycle Lift
set_option maxHeartbeats 16800000
set_option maxRecDepth 16806

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
theorem each_pair (g : Upright L) (v : Window d) (k i : Fin d) :
    live L v k * live L v i ≤
      (if i=k then 1 else 0)*live L v k + alt k (arrival L i k) v := by
  have a := live_bit L v i
  have b := live_bit L v k
  by_cases e : k=i
  · subst i; simp; exact Nat.le_trans (by simpa using Nat.mul_le_mul_left _ b) (Nat.le_add_right _ _)
  by_cases p : live L v k=1
  case neg => rw [show live L v k=0 by omega,Nat.zero_mul];omega
  by_cases q : live L v i=1
  case neg => rw [show live L v i=0 by omega,Nat.mul_zero];omega
  have t := to_arrival g p q e
  rw [p,q];omega

end Ternary.AsphodelDial
