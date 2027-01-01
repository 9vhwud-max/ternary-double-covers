import Ternary.AsphodelLiftSwap

/-! Three rows sharing an actual mark. -/
namespace Ternary.AsphodelClash
open Cycle Lift
set_option maxHeartbeats 15620000
set_option maxRecDepth 15626

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
open AsphodelMove
open AsphodelLift
def EitherWay (L : List (Box d)) (z : Window d) (i j k : Fin d) (t : Ink) : Prop :=
  Forward L (child z k t) z i j k ∨ Forward L (child z k t) z j i k

theorem trapped (h : Double L) (sz : b∈units L z)
    (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (bm : b∈units L (child z m x))
    (ak : EitherWay L z i j k t) (al : EitherWay L z i j l u) (am : EitherWay L z i j m x)
    (p0 : Quiet L z i j k l t u) (p1 : Quiet L z i j k m t x) (p2 : Quiet L z i j l m u x) :
    False := by
  have hk := both_orders h p0 sz bk bl
  have hl := both_orders h p1 sz bk bm
  have hm := both_orders h p2 sz bl bm
  unfold EitherWay at ak al am
  grind

end Ternary.AsphodelClash
