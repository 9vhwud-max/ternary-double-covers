import Ternary.HeavySmallNine

namespace Ternary.Active.Refine.Foot.Offset.Free.Repay
open Lower Chart SupportCode Carrier Dual Cross
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {b c : Box d}
  {Catalog : List (Pair d)}


open Joint
variable {R : List (Box 9)} {D : List (Pair 9)}

private theorem limited {U : List (Box 8)} (cov : Double U) (cheap : C U 1 ≤ 6) :
    1014 ≤ 187*C U 0 + 138*C U 1 + 40*C U 2 := by
  by_cases h : 19*C U 0 + 14*C U 1 + 4*C U 2 ≤ 102
  · rcases eight_tight cov h with a|a|a|a
    · omega
    · have := (sparse_axes cov a.1).1 a.2.1; omega
    · omega
    · omega
  omega

private theorem price (cov : Double R) (small : C R 1 + C R 2 ≤ 6)
    (i : Fin 9) (v : Fin 3) :
    1014 ≤ 187*C (restrictList R i v) 0 +
      138*C (restrictList R i v) 1 + 40*C (restrictList R i v) 2 := by
  apply limited (restrict_double cov i v)
  apply Nat.le_trans _ small
  unfold C
  rw [restrict_total,←total_plus]
  apply total_le; intro b _
  rw [pairs_shrink b i]
  cases axis b i <;> simp [isPair,Side.hit] <;> (repeat' first | omega | split) <;> simp_all

theorem cap_lift (cov : Double R) (small : C R 1 + C R 2 ≤ 6) :
    27378 ≤ 1683*C R 0 + 1478*C R 1 + 832*C R 2 + 240*C R 3 := by
  have a (i : Fin 9) :
      3042 ≤ 187*sum3 (fun v => C (restrictList R i v) 0) +
        138*sum3 (fun v => C (restrictList R i v) 1) +
        40*sum3 (fun v => C (restrictList R i v) 2) := by
    have := price cov small i 0
    have := price cov small i 1
    have := price cov small i 2
    simp only [sum3]; omega
  have t := sumI_mono a
  simp only [sumI_add,sumI_mul,all_axes,Nat.reduceAdd] at t
  rw [show sumI (fun _ : Fin 9 => 3042) = 27378 by decide +kernel] at t
  omega

theorem sharp (cov : Double R) (small : R.length < 512)
    (idx : Cross.Lists R D) (few : D.length ≤ 199) :
    C R 0 = 6 ∧ C R 1 = 0 ∧ C R 2 = 0 ∧ C R 3 = 72 := by
  obtain ⟨_,_,_,c,t,_⟩ := rigidity cov small idx few
  have a := cap_lift cov (by omega)
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Repay
