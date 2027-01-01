import Ternary.AsphodelLoomLetter

/-! A full line sum on one occurrence. -/
namespace Ternary.AsphodelLoom
open Cycle Lift
set_option maxHeartbeats 16510000
set_option maxRecDepth 16516

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse

theorem collapse (b : Box d) (i : Fin d) (v : Window d) :
    across4 (mark b) i v=2*mark b (put v i (pinLetter (axis b i))) := by
  obtain ⟨u,_,hu⟩ := factor v b i
  obtain ⟨s,t⟩ := on_side (axis b i)
  by_cases e : u=1
  · simpa only [across4,mark,child,hu,e,Nat.mul_one,t,ite_true] using s
  have off (a : Option Ink) : vol (put v i a) b≠1 := by
    rw [hu]
    exact fun a => e (Nat.eq_one_of_mul_eq_one_left a)
  simp only [across4,mark,child,off,ite_false,sum3]

end Ternary.AsphodelLoom
