import Ternary.AsphodelPatternBudget

/-! The deficit form of the cubic bound. -/
namespace Ternary.AsphodelPattern
open Cycle Lift
set_option maxHeartbeats 16850000
set_option maxRecDepth 16856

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
theorem budget_cube (g : Upright L) :
    27*(2*4^d-mass L)^3≤8*d^2*(mass L)^3 := by
  have b := budget g.exactTwo
  have q := activity_cube g
  have e := Nat.pow_le_pow_left (show 3*(2*4^d-mass L)≤2*Brant.tally (active L) by omega) 3
  grind

end Ternary.AsphodelPattern
