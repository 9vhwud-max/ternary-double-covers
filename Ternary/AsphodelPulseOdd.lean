import Ternary.AsphodelWeftPages

/-! Read the half-mass parity on a line. -/
namespace Ternary.AsphodelPulse
open Cycle Lift
set_option maxHeartbeats 16530000
set_option maxRecDepth 16536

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
def oddRow (L : List (Box d)) (v : Window d) (i : Fin d) : Prop :=
  across4 (countAt L) i v%4=2

theorem unchanged (L : List (Box d)) (v : Window d) (i : Fin d) (q : Option Ink) :
    oddRow L (put v i q) i ↔ oddRow L v i := by
  simp only [oddRow,across4,child,put_twice]

end Ternary.AsphodelPulse
