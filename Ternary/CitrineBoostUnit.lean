import Ternary.CitrineBoostRule

/-! The base family with no motion. -/
namespace Ternary.CitrineBoost
open Cycle Lift
set_option maxHeartbeats 12550000
set_option maxRecDepth 12556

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
open CitrineTall (pad)
theorem empty : ∃ S : Meter BraidPly.zero, Rule 1 1 1 S := by
  let S : Meter BraidPly.zero := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  refine ⟨S,?_,?_,?_⟩
  · intro x y m
    have e : x=y := rfl
    subst y
    exact ⟨0,0,0,BraidDeep.idle _ _,by
      exact ⟨by decide,by decide,iff_of_true rfl rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
  · intro x y p q d a b v w m n
    exact (CitrineRange.unique m n).2.1
  · intro x y z m n h t
    rfl

end Ternary.CitrineBoost
