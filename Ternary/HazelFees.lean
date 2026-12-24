import Ternary.HazelArrow

/-! Charging only unoccupied letters allows points elsewhere on the same axes. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

noncomputable def tax (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if Xi L i = 0 then
    if Xi L j = 0 then (if shout L i j then 2 else 0) else Xij L i j
  else 0

theorem tax_pair (h : Double L) (i j : Fin d) :
    tax L i j + tax L j i ≤ Xij L i j := by
  classical
  by_cases hi : Xi L i = 0
  · by_cases hj : Xi L j = 0
    · simp only [tax,hi,hj,ite_true]
      by_cases p : shout L i j
      · by_cases q : shout L j i
        · simpa [p,q] using shout_both h hi hj p q
        · have := shout_cost p hj
          simp [p,q]; omega
      · by_cases q : shout L j i
        · have he := shout_cost q hi
          rw [Xij_symm] at he
          simp [p,q]; omega
        · simp [p,q]
    · simp [tax,hi,hj]
  · by_cases hj : Xi L j = 0 <;> simp [tax,hi,hj,Xij_symm L j i]

theorem tax_total (h : Double L) :
    sumI (fun i => sumI (tax L i)) ≤ C L 2 := by
  have ht := sumI_mono (fun i => sumI_mono (tax_pair h i))
  simp only [sumI_add,← Sora.transpose (tax L),sum_Xij] at ht
  omega

theorem tax_row (h : Double L) (hi : Xi L i = 0) :
    2 ≤ sumI (tax L i) ∨ 18 ≤ 3*C L 0 + 2*C L 1 + 4*sumI (tax L i) := by
  classical
  by_cases ht : 2 ≤ sumI (tax L i)
  · exact .inl ht
  right
  let g (v : Z) (j : Fin d) := if Xi L j = 0 then 0 else Y L i j v
  have each (v : Z) : 6 ≤ 3*sources L i v + 2*sumI (g v) := by
    have p := child_cost h i v
    by_cases z : sources L i v = 0
    · obtain ⟨j,hj⟩ := find_odd (fun j => Y L i j v) (zero_odd h z)
      have hn := p.2.2 z j
      have hj' : Xi L j ≠ 0 := by
        intro e
        have a : shout L i j := ⟨v,z,by omega⟩
        have hle := sumI_ge (tax L i) j
        simp [tax,hi,e,a] at hle
        exact ht (by simpa [tax,hi] using hle)
      have u := sumI_ge (g v) j
      simp only [g,hj',ite_false] at u ⊢
      omega
    omega
  have row (j : Fin d) :
      g 0 j + g 1 j + g 2 j ≤ Xi L j + 2*tax L i j := by
    by_cases hj : Xi L j = 0
    · simp [g,hj]
    · have hn : i ≠ j := by intro e; subst j; contradiction
      simp only [g,hj,ite_false,tax,hi,ite_true]
      exact Nat.le_of_eq (Y_sum L i j hn)
  have hs := sumI_mono row
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sum_Xi] at hs
  have s := source_sum L i
  unfold sum3 at s
  have := each 0
  have := each 1
  have := each 2
  omega

theorem sparse (h : Double L) {m : Nat} (q : m ≤ 2)
    (s : 3*C L 0 + 2*C L 1 + 4*m ≤ 18) :
    m*blanks L ≤ C L 2 := by
  apply Nat.le_trans _ (tax_total h)
  unfold blanks; rw [← sumI_mul]
  apply sumI_mono; intro i
  by_cases hi : Xi L i = 0
  · have := tax_row h hi
    rw [quiet,ite_eq_left hi,Nat.mul_one]
    omega
  simp [quiet,hi]

end Ternary.Hazel
