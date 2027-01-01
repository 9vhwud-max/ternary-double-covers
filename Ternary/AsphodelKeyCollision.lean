import Ternary.AsphodelKeyReach

/-! The original owner cannot accompany them. -/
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
theorem no_same (g : Upright L) (p : On L v i)
    (q : On L v j) (ij : i≠j) (di : ThirdAt L v i D)
    (ej : ThirdAt L v j E) (mb : b∈units L v)
    (ha : axis v i≠some a) (hy : axis v j≠some y)
    (ba : omission (axis b i)≠a) (by0 : omission (axis b j)≠y)
    (dy : omission (axis D j)≠y) (ea : omission (axis E i)≠a) : False := by
  have b0 := across mb (at_on g p mb) (at_on g q mb) ba by0
  have d0 := third_reach g p q ij di ha dy
  have e0 := carry_letter (ej.away _ hy) (transverse_pair g q p ij.symm ej) ea
  exact three (g.ceiling _) b0 d0 e0
    (fun h => di.misses (h ▸ mb)) (fun h => ej.misses (h ▸ mb))
    (third_pair_ne g p q ij di ej)

end Ternary.AsphodelKey
