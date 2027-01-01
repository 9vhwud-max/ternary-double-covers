import Ternary.AsphodelOtherResidual

/-! The gap differs from the centre. -/
namespace Ternary.AsphodelSplit
open Cycle Lift
set_option maxHeartbeats 15460000
set_option maxRecDepth 15466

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
/-- Replacing the two free trits, last slot first. -/
theorem across (mb : b∈units L v) (pi : isPair (axis b i)=1)
    (pj : isPair (axis b j)=1) (ei : omission (axis b i)≠a)
    (ej : omission (axis b j)≠y) : b∈units L (Moorhen.square v i j a y) :=
  carry_letter (carry_letter mb pj ej) pi ei

theorem aliasing (h : Double L) (p : Ray L v z i k)
    (a0 : countAt L (child z i a)=0) (z0 : axis z i=some x) : x≠a := by
  intro xeq
  rw [←xeq,child,←z0,put_back] at a0
  have := end_point h p
  omega

end Ternary.AsphodelSplit
