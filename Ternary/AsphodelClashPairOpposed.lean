import Ternary.AsphodelClashPairParallel

/-! Any second row must reverse the orientation. -/
namespace Ternary.AsphodelClashPair
open Cycle Lift
set_option maxHeartbeats 16740000
set_option maxRecDepth 16746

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
open AsphodelCells
variable {m : Fin d}
theorem opposed (g : Upright L) (p : Panel L z i j k (omission (axis b i)))
    (pk : On L z k) (si : Rise L z i l) (sj : Rise L z j l)
    (ij : i≠j) (kl : k≠l) (mb : b∈units L z) :
    Panel L z j i l (omission (axis b j)) := by
  rcases facing_either g si sj ij mb with q|q
  · exact (no_parallel g p q pk si.row kl (si.separate pk)
      (sj.separate pk) si.ne sj.ne).elim
  exact q

end Ternary.AsphodelClashPair
