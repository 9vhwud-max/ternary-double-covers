import Ternary.RidgetopWidth

/-! Accounting for an unclear pair of rows. -/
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

/-- The full line price is earned once per eligible row. -/
noncomputable def offer (L : List (Box d)) (q r : Nat) (a : Ink) (z : Window d)
    (i k : Fin d) := if Entry L q a z i k then linePrice L r k z else 0

noncomputable def defect (L : List (Box d)) (q r : Nat) (z : Window d)
    (i k l : Fin d) :=
  d^2*plusDiag L i k l z + d*(linePrice L r l z * test (q < depth L z i k l))

theorem offer_le (L : List (Box d)) (q r : Nat) (a : Ink) (z : Window d) (i k : Fin d) :
    offer L q r a z i k ≤ linePrice L r k z := by
  unfold offer; split <;> omega

theorem lit (p : 0 < offer L q r a z i k) : Entry L q a z i k := by
  unfold offer at p
  split at p
  · assumption
  omega

/-- Keep the price on l in the depth charge. Only the first term uses two trivial caps. -/
theorem unclear (h : Double L)
    (g : ¬ ClearPair L q z i k l) (r : Nat) (a : Ink) :
    offer L q r a z i k * offer L q r a z i l ≤ defect L q r z i k l := by
  by_cases p : 0 < offer L q r a z i k
  case neg => simp only [Nat.eq_zero_of_not_pos p,Nat.zero_mul,Nat.zero_le]
  have hd : 1≤d := Nat.le_trans (Nat.succ_pos k.val) k.isLt
  have hk := Nat.le_trans (offer_le L q r a z i k) (per_line hd L r k z)
  have hl := offer_le L q r a z i l
  unfold defect
  by_cases u : q < depth L z i k l
  · rw [yes u,Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul hk hl) (Nat.le_add_left ..)
  have w : 1 ≤ plusDiag L i k l z := by
    unfold plusDiag
    by_cases lk : l=k
    · rw [ite_eq_left lk,Nat.one_mul]
      have := nonempty h (lit p).ray.end_tick
      omega
    rw [ite_eq_right lk,Nat.zero_mul,Nat.add_zero]
    exact Nat.one_le_iff_ne_zero.mpr (fun t => g ⟨Ne.symm lk,t,Nat.le_of_not_gt u⟩)
  have b := Nat.mul_le_mul hk (Nat.le_trans hl (per_line hd L r l z))
  have t := Nat.mul_le_mul_left (d^2) w
  rw [Nat.mul_one] at t
  rw [←Nat.pow_two] at b
  exact Nat.le_trans (Nat.le_trans b t) (Nat.le_add_right ..)

end Ternary.Capercaillie
