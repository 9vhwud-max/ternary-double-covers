import Ternary.JuniperwingTable

/-! A total gain estimate for a plan with two branches. -/
namespace Ternary.Juniperwing
open Cycle Lift
set_option maxHeartbeats 6460000
set_option maxRecDepth 6466

open Palehead Greyshrike Maskedowl Wrenlet
variable {d t h : Nat}

theorem slice (h : Nat) (P : Pack d) (A : List (Site t)) (L : List P.Key) :
    A.countP gate * (2 * (L.length * total P L)) ≤
      total (node h t P) (grid A L L) := by
  induction A with
  | nil => simp
  | cons z A ih =>
    rw [grid_first,append_total,List.countP_cons]
    cases o : gate z with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      rw [table P z L L o]
      simp only [↓reduceIte,Nat.succ_mul (A.countP gate)]
      omega

theorem double (h t : Nat) (P : Pack d) (v : Valid P) :
    (sites t).countP gate * (2 * (2^d * total P P.keys)) ≤
      total (node h t P) (node h t P).keys := by
  rw [← v.size]
  exact slice h P (sites t) P.keys

end Ternary.Juniperwing
