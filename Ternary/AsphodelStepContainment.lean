import Ternary.AsphodelStepPosition

/-! The heavy witness lies in a three-coordinate source panel. -/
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
def Clear (L : List (Box d)) (v : Window d) (i j l : Fin d) : Prop :=
  ∀ w, shares [i,j,l] v w → countAt L w≤2

theorem clear_flip (e : Clear L v i j l) : Clear L v j i l :=
  fun w hw => e w (hw.restrict (by intro n hn; simp at hn ⊢; grind))

theorem in_source (ik : i≠k) (jk : j≠k) :
    shares [i,j,l] (child z k t) (site z i j k l a y t r) := by
  rw [at_source ik jk]
  exact ((((same _ _).update (i:=j) (by simp) _).update (i:=i) (by simp) _).update
    (i:=l) (by simp) _)

end Ternary.AsphodelStep
