import Ternary.BraidCountShort

/-! A full trace at one new level meets both power ceilings. -/
namespace Ternary.BraidLoop
open Cycle Lift
set_option maxHeartbeats 9760000
set_option maxRecDepth 9766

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
theorem digit (p : Band k v b) : (t+k*v=0 ∧ b=0) ∨ b<t+k*v := by
  rcases p with ⟨rfl,rfl⟩|p
  · simp
    omega
  exact .inr (Nat.lt_of_lt_of_le p (Nat.le_add_left _ _))

theorem ceiling {same : Prop} (s : Cert k F N h T) (q : F≤k)
    (p : Trace T k F k d a b) (z : d=0 ↔ same) : Limits k F (h+1) d a b same := by
  obtain ⟨x,y,u,v,r,t,e,l,rfl,rfl,g⟩ := p
  have j := BraidCover.bound s e
  have w := BraidCount.both l q (BraidCount.zero s e)
  exact ⟨BraidSplit.power l j.first,
    BraidSplit.power (Nat.lt_of_lt_of_le l q) j.second,
    z,w.symm.trans z,digit g⟩

end Ternary.BraidLoop
