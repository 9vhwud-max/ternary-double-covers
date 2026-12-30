import Ternary.PaleheadSites

/-! Counting addresses and successful forks. -/
namespace Ternary.Palehead
open Cycle Lift
set_option maxHeartbeats 6360000
set_option maxRecDepth 6366

open Reedtail
variable {d : Nat}

theorem count_row (L : List (Box d)) :
    (cells L).countP gate + mom 0 [L] = L.length := by
  cases L with
  | nil => simp [mom,cells]
  | cons a L =>
    rw [cells,List.length_cons,List.range_succ,List.map_append,List.countP_append]
    have e : ((List.range L.length).map (fun i => (a::L,i))).countP (gate (d:=d)) =
        L.length := by
      rw [List.countP_map]
      have h : ∀ i ∈ List.range L.length, (gate ∘ (fun i => (a::L,i))) i = true := by
        intro i hi
        simp [gate,List.mem_range.mp hi]
      rw [List.countP_eq_length.mpr h,List.length_range]
    rw [e]
    simp [gate,mom]

theorem count_table (W : Rows d) :
    (W.flatMap cells).length = mom 1 W ∧
    (W.flatMap cells).countP gate + mom 0 W = (W.flatMap cells).length := by
  induction W with
  | nil => simp [mom]
  | cons L W ih =>
    have k : mom 1 [L] = L.length := by cases L <;> simp [mom]
    have c : (cells L).length = L.length := by simp [cells]
    have a := count_row L
    rw [List.flatMap_cons,List.length_append,List.countP_append,mom_cons 1,mom_cons 0]
    omega

theorem area (d : Nat) : (sites d).length = 2^d :=
  (count_table (rows d)).1.trans (moment_bounds d).1

theorem supply {q : Nat} (h : 1≤q) (u : d=3*q^2) :
    q*(sites d).length ≤ q*(sites d).countP gate + (sites d).length := by
  have a : (sites d).countP gate + mom 0 (rows d) = (sites d).length :=
    (count_table (rows d)).2
  have b := congrArg (fun n => q*n) a
  have c := concentration h u
  rw [Nat.mul_add] at b
  have := area d
  omega

end Ternary.Palehead
