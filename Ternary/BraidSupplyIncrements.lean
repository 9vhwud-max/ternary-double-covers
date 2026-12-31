import Ternary.BraidSupplyJoin

/-! The exact three increments for both kinds of move. -/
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
theorem joined (p : Rise S x z d a b) (q : Rise T l r u v w)
    (m : goes (more X Y) (x,l) (z,r)) (k F j : Nat) :
    Rise (connect k F j S T) (x,l) (z,r) (d+F*u) (a+k*v) (b+j*v+w) := by
  refine ⟨m,pair p.first q.first _,pair p.height q.height _,?_⟩
  change S.b z+j*T.a r+T.b r=S.b x+j*T.a l+T.b l+(b+j*v+w)
  rw [p.index,q.height,q.index,Nat.mul_add]
  omega

theorem stay (p : Rise S x z d a b) (m : goes (more X Y) (x,l) (z,l))
    (k F j : Nat) (T : Meter Y) : Rise (connect k F j S T) (x,l) (z,l) d a b := by
  simpa only [Nat.mul_zero,Nat.add_zero] using joined p (BraidDeep.idle T l) m k F j

theorem enter (p : Rise S x z t t 0) (q : Rise T l r u v w)
    (m : goes (more X Y) (x,l) (z,r)) (k F j : Nat) :
    Rise (connect k F j S T) (x,l) (z,r) (t+F*u) (t+k*v) (j*v+w) := by
  simpa only [Nat.zero_add] using joined p q m k F j

end Ternary.BraidSupply
