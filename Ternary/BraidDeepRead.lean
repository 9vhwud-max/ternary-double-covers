import Ternary.BraidDeepMeter

/-! Decoding a known destination, with one modular auxiliary label. -/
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
def Decoder (N : Nat) (S : Meter X) :=
  ∀ x y z, goes X x z → goes X y z → S.f x=S.f y → S.b x=S.b y →
    S.c x%N=S.c y%N → x=y

def Sync (S : Meter X) := ∀ x y p q d a b v w,
  Rise S x y d a b → Rise S p q d v w → a=v

theorem equal {S : Meter X} (e : Sync S) {x y p q : X.board.Key}
    (l : Rise S x y d a b) (r : Rise S p q u v w) (h : d=u) : a=v := by
  subst u
  exact e _ _ _ _ _ _ _ _ _ l r

theorem fixed {S : Meter X} (e : Sync S) {x y z : X.board.Key}
    (l : Rise S x z d a b) (r : Rise S y z u v w)
    (h : S.f x=S.f y) : S.a x=S.a y := by
  have i := l.first
  have j := r.first
  have k := l.height
  have m := r.height
  have p := equal e l r (by omega)
  omega

end Ternary.BraidDeep
