import Ternary.CitrineEnterDigits

/-! A finite palette packing the whole reserve. -/
namespace Ternary.CitrineEnter
open Cycle Lift
set_option maxHeartbeats 12670000
set_option maxRecDepth 12676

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
open CitrineRange (Limit Rule Read limit stationary changes)
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
def paint (s : Rule F A 1 S) (p : 0<F) (q : 0<A) (e : F*A≤M) : Coloring X M where
  color := tint F A S
  limit := fun _ => Nat.lt_of_lt_of_le
    (ReefLocal.block (Nat.mod_lt _ p) (Nat.mod_lt _ q)) e
  separates := fun _ _ _ => recover s p

theorem distinct (s : Rule F A 1 S) (p : 0<F) (q : 0<A)
    (m : goes X x z) (n : goes X y z) (u : x≠y) :
    tint F A S x≠tint F A S y :=
  fun e => ReefPair.disjoint (paint s p q (Nat.le_refl _)) e u z m n

end Ternary.CitrineEnter
