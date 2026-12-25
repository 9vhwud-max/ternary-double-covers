import Ternary.StiltGap

/-! One-axis rank flows, with the cap at every letter. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

open Petrel (spoke)
def inc (A : List (Box d)) (i : Fin d) (k : Nat) :=
  total A (fun b => if pairs b=k then isPair (axis b i) else 0)

theorem inc_le (A : List (Box d)) (i : Fin d) (k : Nat) : inc A i k ≤ C A k := by
  apply total_le; intro b _
  have := wide_bit b i; unfold wide at this
  split <;> omega

theorem inc_sum (A : List (Box d)) (k : Nat) :
    sumI (fun i => inc A i k) = k*C A k := by
  unfold inc C
  rw [sumI_swap,← total_scale]
  apply congrArg (total A)
  funext b; by_cases h : pairs b=k
  · simp only [h,ite_true,sumI_pairs,Nat.mul_one]
  simp only [h,ite_false,sumI_zero,Nat.mul_zero]

theorem slice_balance (A : List (Box (d+1))) (i : Fin (d+1)) (k : Nat) :
    sum3 (fun v => C (restrictList A i v) k) + inc A i k =
      C A k+2*inc A i (k+1) := by
  rw [per_axis]
  unfold inc C
  rw [← total_scale,← total_plus,← total_plus]
  apply congrArg (total A)
  funext b; rw [pairs_shrink b i]
  cases axis b i <;> simp [isPair] <;> grind

theorem slice_cap (A : List (Box (d+1))) (i : Fin (d+1)) (k : Nat) (v : Z) :
    C (restrictList A i v) k + inc A i k ≤ C A k+inc A i (k+1) := by
  unfold C inc
  rw [restrict_total,← total_plus,← total_plus]
  apply total_le; intro b _
  rw [pairs_shrink b i]
  cases axis b i <;> simp [isPair,Side.hit] <;> grind

theorem columns (A : List (Box d)) (i : Fin d) :
    sum3 (Myrtle.first A i) + Xi A i = C A 1 + 2*spoke A i := by
  have e (j) : sum3 (Y A i j) + Xi A i * (if j=i then 1 else 0) =
      Xi A j+2*Xij A i j := by
    by_cases h : i=j
    · subst j; simp [sum3,y_self,Xij]
    rw [Y_sum A i j h,ite_eq_right (Ne.symm h)]; omega
  have t := congrArg sumI (funext e)
  simp only [sum3,sumI_add,sumI_mul,sumI_delta,sum_Xi,Nat.mul_one] at t
  exact t

theorem inc_two (A : List (Box (d+1))) (i : Fin (d+1)) :
    inc A i 2 = spoke A i := by
  have a := columns A i
  have r : Myrtle.first A i = fun v => C (restrictList A i v) 1 := funext (sumY A i)
  rw [r] at a
  have q := slice_balance A i 1
  rw [show 1+1=2 from rfl,show inc A i 1 = Xi A i from rfl] at q
  omega

end Ternary.Stilt
