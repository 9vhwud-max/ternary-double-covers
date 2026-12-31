import Ternary.BraidFlowMove

/-! Cancelling an unchanged block in the auxiliary residue. -/
namespace Ternary.ReefSlots
open Cycle Lift
set_option maxHeartbeats 9800000
set_option maxRecDepth 9806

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
theorem append (e : a%N=b%N) (w : Nat) : (a+w)%N=(b+w)%N := by
  rw [Nat.add_mod a,Nat.add_mod b,e]

theorem cancel (e : (a+t)%N=(b+t)%N) : a%N=b%N := by
  by_cases u : N=0
  · subst N; simpa using e
  have q := Nat.mod_lt t (Nat.pos_of_ne_zero u)
  have h := append e (N-t%N)
  have j (x : Nat) : (x+t+(N-t%N))%N=x%N := by
    have m : (x+t)%N=(x+t%N)%N := by
      rw [Nat.add_mod x t,Nat.add_mod x (t%N),Nat.mod_mod]
    rw [append m, Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt q),Nat.add_mod_right]
  rwa [j,j] at h

theorem left (e : (t+a)%N=(t+b)%N) : a%N=b%N := by
  rw [Nat.add_comm t a,Nat.add_comm t b] at e
  exact cancel e

end Ternary.ReefSlots
