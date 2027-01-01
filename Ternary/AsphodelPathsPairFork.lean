import Ternary.AsphodelClashPairOpposed

/-! Two rows cannot both reverse another row. -/
namespace Ternary.AsphodelPathsPair
open Cycle Lift
set_option maxHeartbeats 16750000
set_option maxRecDepth 16756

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
open AsphodelClashPair
theorem no_fork (g : Upright L) (p : Panel L z i j k (omission (axis b i)))
    (pk : On L z k) (li : Rise L z i l) (lj : Rise L z j l)
    (mi : Rise L z i m) (mj : Rise L z j m)
    (ij : i≠j) (kl : k≠l) (km : k≠m) (lm : l≠m)
    (mb : b∈units L z) : False :=
  no_parallel g (opposed g p pk li lj ij kl mb) (opposed g p pk mi mj ij km mb)
    li.row mi.row lm lj.ne li.ne mj.ne mi.ne

end Ternary.AsphodelPathsPair
