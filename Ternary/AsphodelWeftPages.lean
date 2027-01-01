import Ternary.AsphodelWeftProduct

/-! The parity rule on a two-dimensional page. -/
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
theorem per_page (L : List (Box d)) (v : Window d) (ij : i≠j) :
    across4 (across4 (countAt L) j) i v %4=0 := by
  induction L with
  | nil => simp [across4,sum3,countAt,units]
  | cons b bs ih =>
    have plus (u : Window d) : countAt (b::bs) u = mark b u + countAt bs u := by
      rw [← count_marks,total_cons,count_marks]
    have lin (f g h : Weight d) (eq : ∀ v, f v=g v+h v)
        (a : Fin d) (v : Window d) :
        across4 f a v = across4 g a v + across4 h a v := by
      simp only [across4,sum3,eq];omega
    rw [lin _ _ _ (lin _ _ _ plus j) i v]
    have := per_box b v ij
    omega

end Ternary.AsphodelWeft
