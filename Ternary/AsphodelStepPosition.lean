import Ternary.AsphodelSwingChart

/-! A heavy off-diagonal with one prescribed source letter. -/
namespace Ternary.AsphodelStep
open Cycle Lift
set_option maxHeartbeats 15580000
set_option maxRecDepth 15586

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
/-- Each label can be chosen before looking at the two transverse positions. -/
theorem off_diagonal (h : Double L) (p : Fan L (child z k t) z i j k a)
    (q : Fan L (child z l u) z i j l a)
    (sz : b∈units L z) (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (ci : dirty L i k l z=0) (cj : dirty L j k l z=0)
    (cc : blemish L k l z=0) (mt : m≠t) (ru : r≠u)
    (mx : axis z k≠some m) (ry : axis z l≠some r) :
    (∃ w, 4≤countAt L (site z i j k l a w t r)) ∨
    (∃ w, 4≤countAt L (site z i j k l a w m u)) := by
  obtain ⟨kl,firm⟩ := sound_pair h p.left.end_tick q.left.end_tick cc
  obtain ⟨x,hx⟩ := letter (tick_live p.left.end_tick)
  obtain ⟨y,hy⟩ := letter (tick_live q.left.end_tick)
  obtain ⟨pk,pl⟩ := build p q kl hx hy ci cj
  by_cases e : Shallow L z i j k l a t r
  · right
    apply corner_heavy h
    exact no_rectangle h pk pl firm mt ru
      (by intro e; exact mx (by rw [e,hx])) (by intro e; exact ry (by rw [e,hy]))
      sz bk bl e
  exact .inl (corner_heavy h e)

end Ternary.AsphodelStep
