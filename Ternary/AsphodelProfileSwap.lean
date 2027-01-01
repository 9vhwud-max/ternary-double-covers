import Ternary.AsphodelSameAtomBudget

/-! Resampling commutes, also with repeated axes. -/
namespace Ternary.AsphodelProfile
open Cycle Lift
set_option maxHeartbeats 15690000
set_option maxRecDepth 15696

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
variable {g : Box d} {m : Fin d} {p q R : Nat}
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
open AsphodelStep
open AsphodelNeighbors
open AsphodelMove (strike)
open AsphodelClash (localized)
open scoped Classical
open Tigerfinch Grayhood Topaza
open AsphodelLow
open AsphodelTap
open AsphodelSignal
open AsphodelSameAtom
theorem swap_axes (i j : Fin d) (F : Weight d) :
    inflate i (inflate j F)=inflate j (inflate i F) := by
  by_cases e : i=j
  · subst j; rfl
  funext w
  simp only [inflate,sum3,child,put_comm _ i j _ _ e]
  omega

end Ternary.AsphodelProfile
