import Ternary.AsphodelDirectionPartners

/-! The third occurrence along a live direction. -/
namespace Ternary.AsphodelPosition
open Cycle Lift
set_option maxHeartbeats 16590000
set_option maxRecDepth 16596

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
structure ThirdAt (L : List (Box d)) (v : Window d) (i : Fin d)
    (f : Box d) : Prop where
  pair : isPair (axis f i)=1
  tip : axis v i=some (omission (axis f i))
  away : ∀ a : Ink, axis v i≠some a → f∈units L (child v i a)

theorem ThirdAt.misses (p : ThirdAt L v i f) : f∉units L v :=
  fun m => avoid m p.pair p.tip

end Ternary.AsphodelPosition
