import Ternary.NardRatioPrice

/-! A uniform supply up to every specified height. -/
namespace Ternary.NardResult
open Cycle Lift
set_option maxHeartbeats 13690000
set_option maxRecDepth 13696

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
open NardRatio (roof price)
theorem schedule (i : Nat) : Reach (roof i) (2^price i) := by
  induction i with
  | zero =>
    simp only [roof,price,Nat.pow_zero,Nat.sub_self,Nat.mul_zero]
    intro t h
    rw [Nat.eq_zero_of_le_zero h,Nat.pow_zero]
    exact CitrineBranch.one
  | succ i ih =>
    rw [NardRatio.increase,←NardRatio.next]
    exact NardWindow.block ih (Nat.le_refl _) (Nat.le_of_eq (NardRatio.payment i)) 5

theorem high (s : Nat) : 2^s≤roof (s+1) := by
  have p := Nat.two_pow_pos s
  rw [roof,Nat.pow_succ]
  omega

end Ternary.NardResult
