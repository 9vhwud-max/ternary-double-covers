import Ternary.BraidPlanPending

/-! Joint potentials when the next slot has index j. -/
namespace Ternary.BraidSupply
open Cycle Lift
set_option maxHeartbeats 9780000
set_option maxRecDepth 9786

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
def connect (k F j : Nat) (S : Meter X) (T : Meter Y) : Meter (more X Y) where
  f := combine X.board Y.board F S.f T.f
  a := combine X.board Y.board k S.a T.a
  b := fun p => S.b p.1+j*T.a p.2+T.b p.2
  c := fun p => S.c p.1+T.c p.2

theorem classify (p : goes (more X Y) (x,l) (z,r)) :
    (goes X x z ∧ r=l) ∨ (Via X x z ∧ goes Y l r ∧ r≠l) := by
  change Move (attach (X.rows x) l (Y.rows l)) (x,l) (z,r) at p
  rcases BraidRoll.classify (Y.sound l) p with q|⟨w,e,u,v,s⟩
  · exact .inl q
  exact .inr ⟨⟨w,e,u⟩,v,s⟩

theorem pair {x y u v d a : Nat} (p : y=x+d) (q : v=u+a) (F : Nat) :
    y+F*v=x+F*u+(d+F*a) := by
  rw [p,q,Nat.mul_add]; omega

end Ternary.BraidSupply
