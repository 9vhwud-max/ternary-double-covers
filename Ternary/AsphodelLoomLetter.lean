import Ternary.AsphodelSummedNecessary

/-! A representative for each side. -/
namespace Ternary.AsphodelLoom
open Cycle Lift
set_option maxHeartbeats 16510000
set_option maxRecDepth 16516

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse

def across4 (F : Weight d) (i : Fin d) (v : Window d) :=
  F (put v i none) + sum3 (fun a => F (child v i a))

def pinLetter : Side → Option Ink
  | .one _ => none
  | .omitOne x => if x=0 then some 1 else some 0

theorem on_side (S : Side) :
    (if overlap none S=1 then 1 else 0) +
    sum3 (fun a => if overlap (some a) S=1 then 1 else 0) = 2 ∧
    overlap (pinLetter S) S=1 := by
  cases S with
  | one x => revert x; decide
  | omitOne x => revert x; decide

end Ternary.AsphodelLoom
