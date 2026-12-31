import Ternary.BraidLoopCeiling

/-! Partial certification and its conversion at the last slot. -/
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
structure Ready (k F N j : Nat) (S : Meter X) (T : Meter Y) : Prop where
  trace : ∀ x z, goes X x z → ∃ d a b,
    Rise S x z d a b ∧ (d=0 ↔ x=z) ∧ Trace T k F j d a b
  read : Decoder N S
  small : Small F S.f X.rows
  aligned : Aligned S.f X.rows

theorem correct (p : Ready k F N j S T) (e : Rise S x y d a b) :
    Trace T k F j d a b := by
  obtain ⟨m,n,r,q,_,u⟩ := p.trace _ _ e.move
  obtain ⟨rfl,rfl⟩ := BraidDeep.common q e rfl rfl
  have eq := Nat.add_left_cancel (q.height.symm.trans e.height)
  rwa [eq] at u

theorem done (p : Ready k F N k S T) (s : Cert k F N h T)
    (q : F≤k) : Cert k F N (h+1) S := by
  refine ⟨?_,?_,p.read⟩
  · intro x y e
    obtain ⟨d,a,b,r,z,t⟩ := p.trace x y e
    exact ⟨d,a,b,r,ceiling s q t z⟩
  intro x y l r d a b a' b' e e'
  exact BraidCount.sync s.sync (correct p e) (correct p e')

end Ternary.BraidLoop
