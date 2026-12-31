import Ternary.BraidSupplyIncrements

/-! A nonidentity child move enters the new index interval. -/
namespace Ternary.BraidFlow
open Cycle Lift
set_option maxHeartbeats 9790000
set_option maxRecDepth 9796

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
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
theorem index (s : Cert k F N h T) (q : Rise T l r u v w)
    (e : r≠l) (j : Nat) : j*v≤j*v+w ∧ j*v+w<(j+1)*v := by
  have n := (BraidCover.positive (BraidCover.bound s q) (Ne.symm e)).2.2
  rw [Nat.succ_mul]; omega

theorem add (s : Cert k F N h T) (q : Rise T l r u v w) (m : t<F)
    (e : r≠l) (j : Nat) :
    Trace T k F (j+1) (t+F*u) (t+k*v) (j*v+w) :=
  ⟨l,r,u,v,w,t,q,m,rfl,rfl,.inr (index s q e j).2⟩

theorem positive (s : Cert k F N h T) (q : Rise T l r u v w)
    (m : t<F) (e : r≠l) : t+F*u≠0 := by
  have n := (BraidCover.positive (BraidCover.bound s q) (Ne.symm e)).1
  have g := Nat.mul_pos (show 0<F by omega) n
  omega

end Ternary.BraidFlow
