import Ternary.MyrrhBloomHalf

/-! A variable-scale law for reserve moves. -/
namespace Ternary.CitrineRange
open Cycle Lift
set_option maxHeartbeats 12530000
set_option maxRecDepth 12536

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
structure Limit (F A g d a b : Nat) (same : Prop) : Prop where
  signal : d<F
  height : a<A
  zero : d=0 ↔ same
  gap : (d=0 ∧ a=0 ∧ b=0) ∨ (0<d ∧ b+g≤a)

def Read (S : Meter X) :=
  ∀ x y z, goes X x z → goes X y z → S.f x=S.f y → S.b x=S.b y → x=y

structure Rule (F A g : Nat) (S : Meter X) : Prop where
  found : ∀ x y, goes X x y → ∃ d a b, Rise S x y d a b ∧ Limit F A g d a b (x=y)
  sync : Sync S
  read : Read S

theorem unique (p : Rise S x y d a b) (q : Rise S x y u v w) :
    d=u ∧ a=v ∧ b=w :=
  ⟨Nat.add_left_cancel (p.first.symm.trans q.first),
   Nat.add_left_cancel (p.height.symm.trans q.height),
   Nat.add_left_cancel (p.index.symm.trans q.index)⟩

end Ternary.CitrineRange
