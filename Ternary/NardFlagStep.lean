import Ternary.NardFlagAxes

/-! Multiplying the supply under that fixed slope. -/
namespace Ternary.NardFlag
open Cycle Lift
set_option maxHeartbeats 13660000
set_option maxRecDepth 13666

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
open NardSteps (cap factor)
theorem step (b : Supply (2^H) J) (p : h≤2^s) (v : 5*h≤H+5) :
    Supply (2^(H+h)) (factor s*J) := by
  have a : 2*2^h=2^(h+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨B,t⟩ := NardCache.gate (h+1) (s+1) (NardSteps.jump p) (2^h) (Nat.le_of_eq a)
  rw [Nat.pow_add]
  exact CitrineWalk.adjoin b B (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    (NardSteps.positive s).1 a.symm (arity v) (NardSteps.signal p)
    (Nat.le_trans (Nat.le_of_succ_le t) (axes v))

end Ternary.NardFlag
