import Ternary.CitrineBranchYield

/-! Growth of the variable height bound. -/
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
theorem big {y : Nat} (x : Nat) (p : 0<y) : x≤x*y := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (show 1≤y from p)

theorem height (p : 0<n) (q : 0<J) (r : 0<M) (f : F≤M) (a : A≤n*J)
    (e : k≤n*M) (g : G≤J) (u : k=2*m) :
    k*F+k*(A+k*G)≤n*m*(8*M*J) := by
  have x : F≤n*M*J := Nat.le_trans f (Nat.le_trans
    (by rw [Nat.mul_comm n M]; exact big M p) (big _ q))
  have y : A≤n*M*J := Nat.le_trans a (Nat.mul_le_mul_right J (big n r))
  have z : k*G≤n*M*J := Nat.mul_le_mul e g
  calc
    _ = k*(F+(A+k*G)) := (Nat.mul_add _ _ _).symm
    _ ≤ k*(4*(n*M*J)) := Nat.mul_le_mul_left _ (by omega)
    _ = n*m*(8*M*J) := by rw [u,show 8=2*4 by decide]; ac_rfl

end Ternary.CitrineMixed
