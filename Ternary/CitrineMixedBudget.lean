import Ternary.CitrineMixedHeight

/-! Width and signal growth in terms of the common budget. -/
namespace Ternary.CitrineMixed
open Cycle Lift
set_option maxHeartbeats 12690000
set_option maxRecDepth 12696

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
theorem dimension (u : k=2*m) (p : 0<m) (q : 0<J) (r : 0<M)
    (e : D≤n*M) (a : d≤n*J) : D+k*d≤n*m*(8*M*J) := by
  have i : D≤n*m*(M*J) := by
    apply Nat.le_trans e
    calc
      _ ≤ n*M*(m*J) := big _ (Nat.mul_pos p q)
      _ = _ := by ac_rfl
  have w : k*d≤2*(n*m*(M*J)) := by
    apply Nat.le_trans (Nat.mul_le_mul_left k a)
    calc
      _ ≤ k*(n*J)*M := big _ r
      _ = _ := by rw [u]; ac_rfl
  rw [show n*m*(8*M*J)=8*(n*m*(M*J)) by ac_rfl]
  omega

theorem signal (p : F≤M) (q : G≤J) : F*G≤8*M*J :=
  Nat.mul_le_mul (Nat.le_trans p (by omega)) q

end Ternary.CitrineMixed
