import Ternary.AsphodelArchRepeat

/-! Find two strips that move together. -/
namespace Ternary.AsphodelArch
open Cycle Lift
set_option maxHeartbeats 16720000
set_option maxRecDepth 16726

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
theorem double_strip (p : Panel L z i j k a) (q : On L z l) (kl : k≠l) :
    ∃ D E, Strip L z i j k a D ∧ Strip L z i j k a E ∧ D≠E ∧
      omission (axis D l)=omission (axis E l) := by
  obtain ⟨C,D,E,c0,d0,e0,cd,ce,de,_⟩ := p
  obtain ⟨x,hx⟩ := q.ink
  have neq {B : Box d} (s : Strip L z i j k a B) : x≠omission (axis B l) :=
    fun h => (s.flank _ q kl).2 (by rw [hx,h])
  rcases repeats (neq c0) (neq d0) (neq e0) with h|h|h
  · exact ⟨C,D,c0,d0,cd,h⟩
  · exact ⟨C,E,c0,e0,ce,h⟩
  exact ⟨D,E,d0,e0,de,h⟩

end Ternary.AsphodelArch
