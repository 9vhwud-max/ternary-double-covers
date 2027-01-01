import Ternary.CitrineWalkBinary

/-! The cost of a gate in a finite range of scales. -/
namespace Ternary.CitrineCarry
open Cycle Lift
set_option maxHeartbeats 12710000
set_option maxRecDepth 12716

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
def scale (s : Nat) := s+4
def cap (s : Nat) := 2^(scale s+scale s)
def factor (s : Nat) := 8*cap s

theorem positive (s : Nat) : 0<cap s ∧ 0<factor s :=
  ⟨Nat.two_pow_pos _,Nat.mul_pos (by decide) (Nat.two_pow_pos _)⟩

theorem edge (p : h≤2^s) : 3*(h+1+1)≤2^(scale s) := by
  have v := Nat.two_pow_pos s
  rw [scale,Nat.pow_add]
  change 3*(h+1+1)≤2^s*16
  omega

end Ternary.CitrineCarry
