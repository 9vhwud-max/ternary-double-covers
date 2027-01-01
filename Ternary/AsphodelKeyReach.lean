import Ternary.AsphodelLedgeCross

/-! Place two column thirds at a common point. -/
namespace Ternary.AsphodelKey
open Cycle Lift
set_option maxHeartbeats 16670000
set_option maxRecDepth 16676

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
theorem third_pair_ne (g : Upright L) (p : On L v i)
    (q : On L v j) (ij : i≠j) (di : ThirdAt L v i D) (ej : ThirdAt L v j E) :
    D≠E := by
  obtain ⟨y,hy⟩ := q.ink
  intro h
  have n := transverse_omit g p q ij di hy
  rw [h] at n
  exact n (Option.some.inj (ej.tip.symm.trans hy))

theorem third_reach (g : Upright L) (p : On L v i)
    (q : On L v j) (ij : i≠j) (di : ThirdAt L v i D)
    (na : axis v i≠some a) (ny : omission (axis D j)≠y) :
    D∈units L (Moorhen.square v i j a y) := by
  have m := carry_letter (di.away a na) (transverse_pair g p q ij di) ny
  unfold Moorhen.square
  rwa [child,child,put_comm _ i j _ _ ij] at m

end Ternary.AsphodelKey
