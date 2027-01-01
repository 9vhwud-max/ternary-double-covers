import Ternary.AsphodelMiddleCentre

/-! The second owner can also reach a corner with the original two trits. -/
namespace Ternary.AsphodelMiddle
open Cycle Lift
set_option maxHeartbeats 15540000
set_option maxRecDepth 15546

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
theorem side_to_corner (p : RowAt L z i j k l a t x)
    (hf : f∈units L (child z k t)) (fx : omission (axis f k)=x)
    (hm : m≠x) (fr : omission (axis f l)≠r) :
    f∈units L (cross z k l m r) := by
  have hl : isPair (axis f l)=1 :=
    clean_pair p.first (by simp) ((same _ _).update (i:=k) (by simp) _) hf
  have he := carry_letter hf (host p.fan.left.ak hf)
    (show omission (axis f k)≠m by rw [fx]; exact hm.symm)
  rw [child,child,put_twice] at he
  exact carry_letter he hl fr

theorem off_centre (p : RowAt L z i j k l a t x)
    (mb : b∈units L z) (fx : omission (axis f k)=x) : b≠f := by
  intro e
  rw [←e] at fx
  exact skip mb (host p.fan.left.end_tick mb) p.centre fx

end Ternary.AsphodelMiddle
