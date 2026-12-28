import Ternary.WoodhenDegree

/-! Shared directions of an ordinary line triangle. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

theorem fixed (L : List (Box (d+1))) (i : Fin (d+1)) (k : Nat) :
    sum3 (fun v => C (restrictList L i v) k) + D L k i =
      C L k + 2*D L (k+1) i := by
  simp only [sum3,C,D,restrict_total,Nat.two_mul,← total_plus]
  congr 1
  funext b
  rw [pairs_shrink b i]
  have z := side_total (axis b i)
  have e : isPair (axis b i) ≤ 1 := by cases axis b i <;> simp [isPair]
  by_cases t : pairs (shrink b i)=k
  · simp only [t,ite_true,Nat.mul_one]
    split <;> split <;> omega
  · simp only [ite_eq_right t,Nat.mul_zero]
    split <;> split <;> omega

theorem fixed_points (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => C (restrictList L i v) 0) = C L 0 + 2*D L 1 i := by
  have h := fixed L i 0
  simp only [Nat.zero_add] at h
  have y := sumI_ge (D L 0) i
  rw [degree_sum] at y
  omega

theorem point_cap (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    C (restrictList L i v) 0 ≤ C L 0 + D L 1 i := by
  rw [C,restrict_total,C,D,← total_plus]
  apply total_le
  intro b _
  have z := side_le (axis b i) v
  rw [pairs_shrink b i]
  have e : isPair (axis b i) ≤ 1 := by cases axis b i <;> simp [isPair]
  by_cases t : pairs (shrink b i)=0
  · simp only [t,Nat.zero_add,ite_true,Nat.mul_one]
    split <;> split <;> omega
  · simp [t]

theorem direction (h : Mixed A U) (p : C A 0=0) (i : Fin (d+1)) :
    D A 1 i≠1 := by
  intro e
  have g (v) : C (restrictList A i v) 0=0 := by
    have := point_cap A i v
    have := congruence (letter h i v)
    omega
  have z := fixed_points A i
  simp [sum3,g,e,p] at z

theorem triple (h : Mixed A U) (p : C A 0=0) (q : C A 1=3)
    (i : Fin (d+1)) (x : 0<D A 1 i) : D A 1 i=3 := by
  have r : 2*sumI (fun j => if 0<D A 1 j then 1 else 0) ≤ 3 := by
    have e := degree_sum A 1
    rw [← sumI_mul]
    apply Nat.le_trans _ (show sumI (D A 1) ≤ 3 by omega)
    apply sumI_mono
    intro j
    have := direction h p j
    split <;> omega
  have z := degree_sum A 1
  have u : sumI (D A 1) ≤ (D A 1 i) * sumI (fun j => if 0<D A 1 j then 1 else 0) := by
    rw [← sumI_mul]
    apply sumI_mono
    intro j
    by_cases v : 0<D A 1 j
    · by_cases a : j=i
      · subst j; simp [x]
      · have g : 2 ≤ sumI (fun j => if 0<D A 1 j then 1 else 0) := by
          have : 2=sumI (fun k => (if k=i then 1 else 0)+(if k=j then 1 else 0)) := by
            rw [sumI_add,sumI_delta,sumI_delta]
          rw [this]
          apply sumI_mono
          intro k
          by_cases f : k=i
          · subst k; simp [x,Ne.symm a]
          by_cases g : k=j
          · subst k; simp [v,a]
          simp [f,g]
        omega
    · simp [Nat.eq_zero_of_not_pos v]
  have y := degree_le A 1 i
  have b : sumI (fun j => if 0<D A 1 j then 1 else 0) ≤ 1 := by omega
  have := Nat.mul_le_mul_left (D A 1 i) b
  omega

end Ternary.Woodhen
