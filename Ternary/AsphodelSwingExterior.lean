import Ternary.AsphodelAngleExclusion

/-! Silence of a dirt charge supplies exactly the required outer axes. -/
namespace Ternary.AsphodelSwing
open Cycle Lift
set_option maxHeartbeats 15570000
set_option maxRecDepth 15576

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
theorem turn_left (u : dirty L i k l z=0) (t : tick L z l=1) :
    Clean L [i,k,l] z l := by
  unfold dirty at u
  apply Classical.byContradiction
  intro bad
  have e := close_bill (I:=[i,k]) t (same [l,i,k] z)
    (by intro n hn; simp at hn ⊢; grind) bad
  omega

theorem turn_right (u : dirty L i k l z=0) (t : tick L z k=1) :
    Clean L [i,l,k] z k := by
  unfold dirty at u
  apply Classical.byContradiction
  intro bad
  have e := close_bill (I:=[i,l]) t (same [k,i,l] z)
    (by intro n hn; simp at hn ⊢; grind) bad
  omega

end Ternary.AsphodelSwing
