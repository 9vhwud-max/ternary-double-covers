import Ternary.AsphodelCellsChoose

/-! Place a strip at a common four-coordinate site. -/
namespace Ternary.AsphodelCells
open Cycle Lift
set_option maxHeartbeats 16730000
set_option maxRecDepth 16736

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
open AsphodelLink
open AsphodelCrossing
open AsphodelSlant
open AsphodelArch
theorem land (p : Strip L z i j k a D)
    (q : On L z l) (kl : k≠l) (ik : i≠k) (jk : j≠k)
    (nt : axis z k≠some t) (jy : omission (axis D j)≠y)
    (lu : omission (axis D l)≠u) : D∈units L (site z i j k l a y t u) := by
  rw [at_source ik jk]
  exact carry_letter (p.hit t y nt jy) (p.flank _ q kl).1 lu

end Ternary.AsphodelCells
