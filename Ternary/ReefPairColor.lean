import Ternary.ReefLocalLimit

/-! A destination and one natural color determine the originating key. -/
namespace Ternary.ReefPair
open Cycle Lift
set_option maxHeartbeats 9860000
set_option maxRecDepth 9866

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
open BraidDeep (goes Meter)
open BraidCover (Cert)
open ReefLocal (shade)
open BraidKeys (Mean)
variable {M G : Nat}
structure Coloring (X : Family) (M : Nat) where
  color : X.board.Key → Nat
  limit : ∀ x, color x<M
  separates : ∀ x y z, goes X x z → goes X y z → color x=color y → x=y

def paint {S : Meter X} (s : Cert k F N h S) (p : 0<k) (q : 0<F) (u : 0<N) :
    Coloring X (N*(k*F)^h) where
  color := shade k F N h S
  limit := ReefLocal.limit p q u h S
  separates := fun _ _ _ => ReefLocal.separate s p q

theorem disjoint (L : Coloring X M) {x y : X.board.Key}
    (m : L.color x=L.color y) (n : x≠y) (z : X.board.Key) (a : goes X x z) :
    ¬goes X y z := fun b => n (L.separates _ _ _ a b m)

end Ternary.ReefPair
