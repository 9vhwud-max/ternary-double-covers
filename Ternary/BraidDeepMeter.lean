import Ternary.BraidHoldDimension

/-! Four key potentials and the three nonnegative increments of a reserve move. -/
namespace Ternary.BraidDeep
open Cycle Lift
set_option maxHeartbeats 9720000
set_option maxRecDepth 9726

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
def goes (X : Family) (x y : X.board.Key) := Move (X.rows x) x y

structure Meter (X : Family) where
  f : X.board.Key → Nat
  a : X.board.Key → Nat
  b : X.board.Key → Nat
  c : X.board.Key → Nat

structure Rise (S : Meter X) (x y : X.board.Key) (d a b : Nat) : Prop where
  move : goes X x y
  first : S.f y=S.f x+d
  height : S.a y=S.a x+a
  index : S.b y=S.b x+b

theorem idle (S : Meter X) (x : X.board.Key) : Rise S x x 0 0 0 :=
  ⟨List.mem_cons_self,rfl,rfl,rfl⟩

theorem common {S : Meter X} {x y z : X.board.Key}
    (p : Rise S x z d a b) (q : Rise S y z u v w)
    (l : S.f x=S.f y) (m : S.b x=S.b y) : d=u ∧ b=w := by
  have e := p.first
  have f := q.first
  have g := p.index
  have r := q.index
  omega

end Ternary.BraidDeep
