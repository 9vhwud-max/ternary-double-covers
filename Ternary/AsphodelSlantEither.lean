import Ternary.AsphodelSlantFacing

/-! Orient any two arriving columns. -/
namespace Ternary.AsphodelSlant
open Cycle Lift
set_option maxHeartbeats 16710000
set_option maxRecDepth 16716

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
theorem facing_either (g : Upright L) (si : Rise L z i k) (sj : Rise L z j k)
    (ij : i≠j) (mb : b∈units L z) :
    Panel L z i j k (omission (axis b i)) ∨ Panel L z j i k (omission (axis b j)) := by
  obtain ⟨t,nt,mt⟩ := jump g si.row mb
  have pi := si.step t nt
  have pj := sj.step t nt
  obtain ⟨D,di⟩ := third_at g pi
  obtain ⟨E,ej⟩ := third_at g pj
  rcases some_other g pi pj ij di ej mt with e|e
  · exact Or.inl (facing g si sj ij mb nt mt di ej e)
  exact Or.inr (facing g sj si ij.symm mb nt mt ej di e)

end Ternary.AsphodelSlant
