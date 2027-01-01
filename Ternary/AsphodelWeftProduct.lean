import Ternary.AsphodelLoomCollapse

/-! Four incidences per occupied page. -/
namespace Ternary.AsphodelWeft
open Cycle Lift
set_option maxHeartbeats 16520000
set_option maxRecDepth 16526

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
theorem per_box (b : Box d) (v : Window d) (ij : i≠j) :
    across4 (across4 (mark b) j) i v % 4=0 := by
  let u := put v j (pinLetter (axis b j))
  have a : across4 (across4 (mark b) j) i v = 2*across4 (mark b) i u := by
    unfold across4
    have hu (q : Option Ink) :
        across4 (mark b) j (put v i q)=2*mark b (put u i q) := by
      rw [collapse, put_comm _ i j _ _ ij]
    change across4 (mark b) j (put v i none) +
      sum3 (fun a => across4 (mark b) j (put v i (some a))) = _
    simp only [hu,sum3,child,Nat.mul_add]
  rw [a,collapse]
  omega

end Ternary.AsphodelWeft
