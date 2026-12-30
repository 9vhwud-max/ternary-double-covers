import Ternary.CapercaillieMoment

/-! An aggregate bound on the surviving terms. -/
namespace Ternary.Capercaillie
open Lower Chart
set_option maxHeartbeats 5920000
set_option maxRecDepth 5926

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}

/-- Sum over columns before using the budget for the three line prices. -/
theorem kept_sum (h : Double L) (hd : 1≤d) (q r : Nat) (a : Ink) (z : Window d) :
    sumI (fun i => triples (kept L q r a z i)) ≤ 6*q*((r+2)*d)^3 := by
  let f : Quad d := fun k i l m => kept L q r a z i k l m
  change quads (fun i k l m => f k i l m) ≤ _
  rw [swap_rows f,last_row]
  have t (k l m : Fin d) : sumI (fun i => f k i l m) ≤
      linePrice L r k z * linePrice L r l z * linePrice L r m z * (6*q) := by
    simp only [f,kept,sumI_mul]
    exact Nat.mul_le_mul_left _ (triple_width h q a z k l m)
  apply Nat.le_trans (triple_mono t)
  simp only [triples,axis_mul,sumI_mul]
  have := Nat.mul_le_mul_left (6*q) (Nat.pow_le_pow_left (line_budget hd L r z) 3)
  grind

end Ternary.Capercaillie
