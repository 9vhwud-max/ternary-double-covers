import Ternary.CitrineCarryPrice

/-! A local condition for extending the exponent. -/
namespace Ternary.CitrineRead
open Cycle Lift
set_option maxHeartbeats 12720000
set_option maxRecDepth 12726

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
open CitrineCarry (scale cap factor)
theorem arity (v : scale s*h≤H+scale s) : 2^(h+1)≤2^H*cap s := by
  have p : 0<scale s := by unfold scale; omega
  have t : h≤scale s*h := by rw [Nat.mul_comm]; exact CitrineMixed.big h p
  rw [cap,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem step (b : Supply (2^H) J) (p : h≤2^s) (v : scale s*h≤H+scale s) :
    Supply (2^(H+h)) (factor s*J) :=
  CitrineWalk.step b (CitrineCarry.positive s).1 (arity v)
    (CitrineCarry.cost p) (CitrineCarry.axes p v)

end Ternary.CitrineRead
