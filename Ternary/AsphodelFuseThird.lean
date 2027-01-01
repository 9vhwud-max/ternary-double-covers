import Ternary.AsphodelFuseOrder

/-! Three distinct owners cannot occur on a light window. -/
namespace Ternary.AsphodelFuse
open Cycle Lift
set_option maxHeartbeats 15430000
set_option maxRecDepth 15436

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
theorem alone (n : countAt L v≤2) (hb : b∈units L v) (he : e∈units L v)
    (q : b≠e) (hf : f∈units L v) : f=b ∨ f=e := by
  unfold countAt at n
  cases u : units L v with
  | nil => rw [u] at hb; contradiction
  | cons a r =>
    rw [u] at hb he hf n
    cases r with
    | nil => simp at hb he; grind
    | cons x xs =>
      have hz : xs=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at n; omega
      subst xs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb he hf
      grind

theorem three (n : countAt L v≤2) (hb : b∈units L v) (he : e∈units L v)
    (hf : f∈units L v) (q : b≠e) (r : b≠f) (s : e≠f) : False := by
  rcases alone n hb he q hf with p | p
  · exact r p.symm
  exact s p.symm

end Ternary.AsphodelFuse
