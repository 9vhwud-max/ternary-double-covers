import Ternary.AsphodelRevealDiagonals

/-! There are four choices for two outer omissions. -/
namespace Ternary.AsphodelAngle
open Cycle Lift
set_option maxHeartbeats 15560000
set_option maxRecDepth 15566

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
theorem corners (F G : Ink → Prop) (hf : F r ∨ F u) (hg : G m ∨ G t)
    (a : F r → G m → False) (b : F u → G t → False)
    (c : F r → G t → False) (d : F u → G m → False) : False := by
  rcases hf with h|h <;> rcases hg with g|g
  · exact a h g
  · exact c h g
  · exact d h g
  exact b h g

theorem two_options (f : Ink) (r u : Ink) (r0 : r≠u) :
    f≠r ∨ f≠u := by grind

end Ternary.AsphodelAngle
