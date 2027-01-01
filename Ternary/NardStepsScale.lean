import Ternary.NardCacheGate

/-! A stage-dependent budget for the signal and the board. -/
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
def cap (s : Nat) := 2^(6*s+20)
def factor (s : Nat) := 8*cap s

theorem positive (s : Nat) : 0<cap s ∧ 0<factor s :=
  ⟨Nat.two_pow_pos _,Nat.mul_pos (by decide) (Nat.two_pow_pos _)⟩

theorem jump (q : h≤2^s) : h+1≤2^(s+1) := by
  have t := Nat.two_pow_pos s
  rw [Nat.pow_succ]
  omega

theorem power (s : Nat) : s+1+1≤span (s+1+1) := by
  unfold span
  apply Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=s+1+1)))
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Ternary.NardSteps
