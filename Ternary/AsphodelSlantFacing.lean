import Ternary.AsphodelCrossingSecond

/-! Three strips corresponding to one orientation. -/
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
theorem facing (g : Upright L) (si : Rise L z i k) (sj : Rise L z j k)
    (ij : i≠j) (mb : b∈units L z) (nt : axis z k≠some t)
    (mt : b∈units L (child z k t)) (di : ThirdAt L (child z k t) i D)
    (ej : ThirdAt L (child z k t) j E)
    (ea : omission (axis E i)≠omission (axis b i)) :
    Panel L z i j k (omission (axis b i)) := by
  obtain ⟨C,cs⟩ := third_at g si.row
  have pi := si.step _ nt
  have pj := sj.step _ nt
  have ct := cs.away _ nt
  have p0 := (pair_both g si mb cs).1
  have n0 := (pair_both g sj mb cs).2.2
  have c : Strip L z i j k (omission (axis b i)) C := core_strip g si sj cs mb
  have d0 : Corner L z i k D t := ⟨si,nt,di⟩
  have e0 : Corner L z j k E t := ⟨sj,nt,ej⟩
  refine ⟨C,D,E,c,first_strip g d0 sj ij (avoid mb p0),second_strip g si e0 ij ea,
    fun h => di.misses (h ▸ ct), fun h => ej.misses (h ▸ ct),
    third_pair_ne g pi pj ij di ej,?_⟩
  rw [other_forces g pi pj ij di ej mt ea]
  exact n0.symm

end Ternary.AsphodelSlant
