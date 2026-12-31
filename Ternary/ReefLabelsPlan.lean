import Ternary.ReefPairTree

/-! Encoding the colored entries by the packing interface. -/
namespace Ternary.ReefLabels
open Cycle Lift
set_option maxHeartbeats 9870000
set_option maxRecDepth 9876

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
def plan (L : Coloring X M) : Pack X.board.d where
  Key := X.board.Key
  keys := X.board.keys
  box := X.board.box
  extras := fun x => (X.rows x).extra
  score := fun x => BraidTree.gain (X.rows x)-1
  fst := L.color
  snd := fun _ => 0

theorem gain (L : Coloring X M) (x : X.board.Key) :
    Wrenlet.gain (plan L) x=BraidTree.gain (X.rows x) := by
  change 1+(BraidTree.gain (X.rows x)-1)=_
  have j := BraidTree.positive (X.sound x)
  omega

theorem mean (L : Coloring X M) (q : Mean G X.rows) :
    G*(plan L).keys.length≤mass (plan L).keys (Wrenlet.gain (plan L)) := by
  have e : Wrenlet.gain (plan L)=(fun x : X.board.Key => BraidTree.gain (X.rows x)) :=
    funext (gain L)
  rw [e]
  exact q

end Ternary.ReefLabels
