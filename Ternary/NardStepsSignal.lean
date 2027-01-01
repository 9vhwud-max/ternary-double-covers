import Ternary.NardStepsScale

/-! Bounding all signal increments at one scale. -/
namespace Ternary.NardSteps
open Cycle Lift
set_option maxHeartbeats 13650000
set_option maxRecDepth 13656

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
open CitrineBranch (Supply moreRoom)
open CitrineRead (Reach)
open CitrineLift (capital)
open NardSaved (span)
open NardCache (width)
theorem signal (q : h≤2^s) : width (s+1) (h+1)≤cap s := by
  have p := Nat.two_pow_pos s
  have v : h+1+1≤2^(s+2) := by
    rw [Nat.pow_add]
    change h+1+1≤2^s*4
    omega
  have t : s+1+1+span (s+1+1)≤2^(5*(s+1+1)+1) := by
    rw [Nat.pow_succ]
    have w := power s
    unfold span at *
    omega
  rw [width]
  refine Nat.le_trans (show _≤(h+1+1)*(s+1+1+span (s+1+1)) from ?_) ?_
  · rw [Nat.add_mul (h+1) 1,Nat.one_mul]
    omega
  apply Nat.le_trans (Nat.mul_le_mul v t)
  rw [cap,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Ternary.NardSteps
