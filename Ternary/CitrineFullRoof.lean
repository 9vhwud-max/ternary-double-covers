import Ternary.CitrineStartInduction

/-! A budget uniform over every requested gain exponent. -/
namespace Ternary.CitrineFull
open Cycle Lift
set_option maxHeartbeats 12740000
set_option maxRecDepth 12746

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
open CitrineRead (Reach)
open CitrineStart (roof stages)
open ReefNotice (Target)
variable {e U C : Nat}
def cost (s : Nat) := factor s^(scale s*(s+1))

theorem positive (s : Nat) : 0<cost s := Nat.pow_pos (CitrineCarry.positive s).2

theorem high (s : Nat) : 2^s≤roof s (s+1) := by
  have p := Nat.two_pow_pos s
  rw [roof,Nat.pow_succ,Nat.mul_comm]
  apply Nat.le_trans (show 2^s≤2^s*2-1 by omega)
  exact CitrineMixed.big _ (by unfold scale; omega)

theorem every (s : Nat) : Reach (2^s) (cost s) := by
  intro t u
  exact stages s (s+1) (Nat.le_refl _) t (Nat.le_trans u (high s))

end Ternary.CitrineFull
