import Ternary.AsphodelMateForce

/-! A rectangular support certificate for one actual box. -/
namespace Ternary.AsphodelLink
open Cycle Lift
set_option maxHeartbeats 16690000
set_option maxRecDepth 16696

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
open AsphodelPosition
open AsphodelPlaces
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
open AsphodelTrap
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
open AsphodelMate
/-- At a fixed column letter, a box reaches all but one position of
    the other column at both alternatives of its own row. -/
structure Strip (L : List (Box d)) (z : Window d) (i j k : Fin d)
    (a : Ink) (B : Box d) : Prop where
  home : axis z k=some (omission (axis B k))
  flank : ∀ l, On L z l → k≠l →
    isPair (axis B l)=1 ∧ axis z l≠some (omission (axis B l))
  hit : ∀ t y, axis z k≠some t → omission (axis B j)≠y →
    B∈units L (Moorhen.square (child z k t) i j a y)

def Panel (L : List (Box d)) (z : Window d) (i j k : Fin d) (a : Ink) : Prop :=
  ∃ C D E, Strip L z i j k a C ∧ Strip L z i j k a D ∧ Strip L z i j k a E ∧
    C≠D ∧ C≠E ∧ D≠E ∧ omission (axis C j)≠omission (axis D j)

end Ternary.AsphodelLink
