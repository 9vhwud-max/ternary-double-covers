import Ternary.AsphodelArchDouble

/-! Reach any prescribed trit of the other column. -/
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
theorem choose_strip (p : Panel L z i j k a) (y : Ink) :
    ∃ C, Strip L z i j k a C ∧ omission (axis C j)≠y := by
  obtain ⟨C,D,_,c0,d0,_,_,_,_,ne⟩ := p
  by_cases e : omission (axis C j)=y
  · exact ⟨D,d0,by rw [←e]; exact ne.symm⟩
  exact ⟨C,c0,e⟩

theorem separate (p : Strip L z i j k a D)
    (q : Strip L z i j l a C) (r : On L z l) (kl : k≠l) : D≠C :=
  fun h => (p.flank _ r kl).2 (by rw [h];exact q.home)

end Ternary.AsphodelCells
