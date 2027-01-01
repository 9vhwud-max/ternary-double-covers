import Ternary.AsphodelPulseOdd

/-! The two possible residues of its full mass. -/
namespace Ternary.AsphodelPulse
open Cycle Lift
set_option maxHeartbeats 16530000
set_option maxRecDepth 16536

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
theorem row_even (h : Double L) (v : Window d) (i : Fin d) :
    across4 (countAt L) i v %2=0 := by
  have e (x : Window d) : countAt L x%2=0 := even_units h x
  have := e (put v i none)
  have a := e (child v i 0)
  have b := e (child v i 1)
  have c := e (child v i 2)
  simp only [across4,sum3]
  omega

theorem mod_split (h : Double L) (v : Window d) (i : Fin d) :
    across4 (countAt L) i v %4 = 0 ∨ oddRow L v i := by
  have := row_even h v i
  unfold oddRow
  omega

end Ternary.AsphodelPulse
