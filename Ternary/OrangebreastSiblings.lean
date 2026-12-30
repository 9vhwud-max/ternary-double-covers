import Ternary.LightwingDemand

/-! Three truncated linear payments on one line. -/
namespace Ternary.Orangebreast
open Lower Chart
set_option maxHeartbeats 5960000
set_option maxRecDepth 5966

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer
open Goosefinch
open Lightwing
open Cloudfinch

/-- A line with a large maximum can pay for all three truncated degrees at once. -/
theorem linear_siblings (d R u v w : Nat) :
    d*min R u + d*min R v + d*min R w ≤
      quoteAt d (3*R) (max u (max v w)) * (u+v+w) := by
  by_cases g : max u (max v w) ≤ 3*R
  · rw [quoteAt,ite_eq_left g]
    have t := Nat.mul_le_mul_left d (show min R u + min R v + min R w ≤ u+v+w by omega)
    grind
  have t := quote_full (d:=d) (Nat.lt_of_not_ge g)
  have p := Nat.mul_le_mul_left d (show min R u + min R v + min R w ≤ 3*R by omega)
  have k := Nat.mul_le_mul_left (quoteAt d (3*R) (max u (max v w)))
    (show max u (max v w) ≤ u+v+w by omega)
  grind

noncomputable def floorPay (L : List (Box d)) (R : Nat) (k : Fin d) (x : Window d) :=
  tick L x k * (d*min R (degree L x))

noncomputable def childPay (L : List (Box d)) (r : Nat) (k : Fin d) (x : Window d) :=
  linePrice L r k x * tick L x k * degree L x

theorem line_lower (L : List (Box d)) (R : Nat) (k : Fin d) :
    Brant.tally (floorPay L R k) ≤ Brant.tally (childPay L (3*R) k) := by
  apply Yellowwing.together (k:=k)
  · intro x e; simp [floorPay,tick,e]
  · intro x e; simp [childPay,tick,e]
  intro x
  have he (a : Ink) : tick L (child x k a) k = ask L (put x k none) k := by
    simp [tick,child,put_twice,axis_put_self]
  have hq (a : Ink) : linePrice L (3*R) k (child x k a) = linePrice L (3*R) k x :=
    line_fixed L (3*R) k x _
  simp only [trio,sum3,floorPay,childPay,he,hq]
  simp only [linePrice,crest]
  have hp := linear_siblings d R (degree L (child x k 0)) (degree L (child x k 1))
      (degree L (child x k 2))
  have ha := Nat.le_trans (sumI_ge (ask L (put x k none)) k) (capacity L _)
  have hg : ask L (put x k none) k = 0 ∨ ask L (put x k none) k = 1 := by omega
  rcases hg with e|e
  · simp [e]
  rw [e]
  grind

end Ternary.Orangebreast
