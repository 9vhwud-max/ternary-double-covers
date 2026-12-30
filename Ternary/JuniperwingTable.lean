import Ternary.RubythroatFind

/-! Summing the gain in one active product sheet. -/
namespace Ternary.Juniperwing
open Cycle Lift
set_option maxHeartbeats 6460000
set_option maxRecDepth 6466

open Palehead Greyshrike Maskedowl Wrenlet
variable {d t h : Nat}

theorem add (P : Pack d) (X Y : List P.Key) :
    total P (X ++ Y) = total P X + total P Y := by
  simp [total,List.sum_append]

theorem append_total (h : Nat) (P : Pack d) (L R : List (Site t × P.Key × P.Key)) :
    total (node h t P) (L ++ R) = total (node h t P) L + total (node h t P) R :=
  add (node h t P) L R

theorem open_node (P : Pack d) (z : Site t) (l r : P.Key) (o : gate z = true) :
    gain (node h t P) (z,l,r) = gain P l + gain P r := by
  change 1 + (if gate z then 1+P.score l+P.score r else 0) =
    (1+P.score l)+(1+P.score r)
  rw [ite_eq_left o]
  omega

theorem row (P : Pack d) (z : Site t) (l : P.Key) (R : List P.Key) (o : gate z = true) :
    total (node h t P) (grid [z] [l] R) = R.length * gain P l + total P R := by
  induction R with
  | nil => simp [grid,total] <;> rfl
  | cons a R ih =>
    rw [grid_third]
    change gain (node h t P) (z,l,a) + total (node h t P) (grid [z] [l] R) = _
    rw [open_node P z l a o,ih,List.length_cons,
        Nat.succ_mul,step_sum]
    omega

theorem table (P : Pack d) (z : Site t) (L R : List P.Key) (o : gate z = true) :
    total (node h t P) (grid [z] L R) =
      R.length * total P L + L.length * total P R := by
  induction L with
  | nil => simp [grid,total] <;> rfl
  | cons a L ih =>
    rw [grid_second,append_total,row P z a R o,ih,List.length_cons,Nat.succ_mul,
        step_sum,Nat.mul_add]
    omega

end Ternary.Juniperwing
