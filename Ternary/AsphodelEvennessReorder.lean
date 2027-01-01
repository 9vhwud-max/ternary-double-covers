import Ternary.AsphodelPulseOptions

/-! Reindex a transverse line at its current trit. -/
namespace Ternary.AsphodelEvenness
open Cycle Lift
set_option maxHeartbeats 16540000
set_option maxRecDepth 16546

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
theorem axis_rule (L : List (Box d)) (v : Window d) (ij : i≠j)
    (x0 : axis v i=some x) (p : t≠x) (q : u≠x) (r : t≠u) :
    (across4 (countAt L) j (put v i none) + (across4 (countAt L) j v +
     across4 (countAt L) j (child v i t) + across4 (countAt L) j (child v i u)))%4=0 := by
  have a := per_page L v ij
  rw [across4, shuffled _ p q r] at a
  have y : child v i x=v := by rw [child,←x0,put_back]
  rw [y] at a
  exact a

end Ternary.AsphodelEvenness
