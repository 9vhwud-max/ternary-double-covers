import Ternary.AsphodelPathsPairFork

/-! Two columns have at most two common rows. -/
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
/-- The entire arrival graph at a single window is free of two columns
    on three distinct rows, without choosing a colour of the owner. -/
theorem no_rectangle (g : Upright L) (ij : i≠j)
    (kl : k≠l) (km : k≠m) (lm : l≠m)
    (ki : Rise L z i k) (kj : Rise L z j k)
    (li : Rise L z i l) (lj : Rise L z j l)
    (mi : Rise L z i m) (mj : Rise L z j m) : False := by
  obtain ⟨b,_,bs⟩ := take_two g ki.row
  have mb := (in_seats bs).mpr (Or.inl rfl)
  rcases facing_either g ki kj ij mb with p|p
  · exact no_fork g p ki.row li lj mi mj ij kl km lm mb
  exact no_fork g p ki.row lj li mj mi ij.symm kl km lm mb

end Ternary.AsphodelPathsPair
