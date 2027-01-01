import Ternary.CitrineWalkExtend

/-! The gate with one more bit than the gain exponent. -/
namespace Ternary.CitrineWalk
open Cycle Lift
set_option maxHeartbeats 12700000
set_option maxRecDepth 12706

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
theorem step (b : Supply (2^H) J) (p : 0<M) (e : 2^(h+1)≤2^H*M)
    (f : (h+1)*(h+1+1)+1≤M) (d : (3*(h+1+1))^(h+1)≤2^H*M) :
    Supply (2^(H+h)) (8*M*J) := by
  obtain ⟨P,a⟩ := MyrrhBloom.half (h+1) (Nat.succ_pos _)
  rw [Nat.pow_add]
  exact adjoin b P (Nat.two_pow_pos _) (Nat.two_pow_pos _) p
    (by rw [Nat.pow_succ,Nat.mul_comm]) e f
    (Nat.le_trans (Nat.le_of_succ_le a) d)

end Ternary.CitrineWalk
