import Ternary.BraidDeepRead

/-! Exact power limits for a valid movement. -/
namespace Ternary.BraidCover
open Cycle Lift
set_option maxHeartbeats 9730000
set_option maxRecDepth 9736

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
structure Limits (k F h d a b : Nat) (same : Prop) : Prop where
  first : d<F^h
  second : a<k^h
  zero : d=0 ↔ same
  still : a=0 ↔ same
  digit : (a=0 ∧ b=0) ∨ b<a

theorem third {same : Prop} (p : Limits k F h d a b same) : b<k^h := by
  have r := p.second
  rcases p.digit with m|m <;> omega

theorem positive (p : Limits k F h d a b (x=y)) (e : x≠y) :
    0<d ∧ 0<a ∧ b<a := by
  have m : d≠0 := fun t => e (p.zero.mp t)
  have n : a≠0 := fun t => e (p.still.mp t)
  rcases p.digit with j|j <;> omega

end Ternary.BraidCover
