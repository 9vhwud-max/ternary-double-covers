import Ternary.MatchPairs

/-! A low total in rank one leaves many blank directions. Each blank
row must pay either for an odd arrow to another blank row, or for
enough incidences with nonblank columns to serve all three sections. -/
namespace Ternary.Joint
open Lower Chart
variable {d : Nat} {L : List (Box d)}

private theorem swap_rows {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

theorem find_odd (p : Fin d → Nat) (h : sumI p % 2 = 1) :
    ∃ j, p j % 2 = 1 := by
  induction d with
  | zero => simp [sumI] at h
  | succ n ih =>
    rw [sumI] at h
    by_cases e : p 0 % 2 = 1
    · exact ⟨0,e⟩
    · obtain ⟨j,hj⟩ := ih (fun j => p j.succ) (by omega)
      exact ⟨j.succ,hj⟩

noncomputable def fee (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if Xi L i = 0 then
    if Xi L j = 0 then (if arrow L i j then 2 else 0) else Xij L i j
  else 0

private theorem fee_pair (h : Double L) (ha : C L 0 = 0) (i j : Fin d) :
    fee L i j + fee L j i ≤ Xij L i j := by
  classical
  by_cases hi : Xi L i = 0
  · by_cases hj : Xi L j = 0
    · by_cases hn : i = j
      · subst j
        have e : ¬arrow L i i := by simp [arrow,Y,total_const]
        simp [fee,hi,e]
      simp only [fee,hi,hj,ite_true]
      by_cases p : arrow L i j
      · by_cases q : arrow L j i
        · simpa [p,q] using both_cost h ha hn hi hj p q
        · have := arrow_cost h ha hn hi hj p
          simp [p,q]; omega
      · by_cases q : arrow L j i
        · have he := arrow_cost h ha (Ne.symm hn) hj hi q
          rw [Xij_symm] at he
          simp [p,q]; omega
        · simp [p,q]
    · simp [fee,hi,hj]
  · by_cases hj : Xi L j = 0 <;> simp [fee,hi,hj,Xij_symm L j i]

theorem fee_total (h : Double L) (ha : C L 0 = 0) :
    sumI (fun i => sumI (fee L i)) ≤ C L 2 := by
  have ht := sumI_mono (fun i => sumI_mono (fee_pair h ha i))
  simp only [sumI_add,← swap_rows (fee L),sum_Xij] at ht
  omega

theorem fee_row (h : Double L) (ha : C L 0 = 0)
    (i : Fin d) (hi : Xi L i = 0) :
    2 ≤ sumI (fee L i) ∨ 9 ≤ C L 1 + 2*sumI (fee L i) := by
  classical
  by_cases ht : 2 ≤ sumI (fee L i)
  · exact .inl ht
  right
  let g (v : Fin 3) (j : Fin d) := if Xi L j = 0 then 0 else Y L i j v
  have each (v : Fin 3) : 3 ≤ sumI (g v) := by
    obtain ⟨j,hj⟩ := find_odd _ (odd_row h ha i hi v)
    have hj' : Xi L j ≠ 0 := by
      intro e
      have a : arrow L i j := ⟨v,hj⟩
      have hle := sumI_ge (fee L i) j
      simp [fee,hi,e,a] at hle
      exact ht (by simpa [fee,hi] using hle)
    have hn := Y_ne_one h ha i hi j v
    apply Nat.le_trans _ (sumI_ge (g v) j)
    simp only [g,hj',ite_false]
    omega
  have row (j : Fin d) :
      g 0 j + g 1 j + g 2 j ≤ Xi L j + 2*fee L i j := by
    by_cases hj : Xi L j = 0
    · simp [g,hj]
    · have hn : i ≠ j := by intro e; subst j; contradiction
      simp only [g,hj,ite_false,fee,hi,ite_true]
      exact Nat.le_of_eq (Y_sum L i j hn)
  have hs := sumI_mono row
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sum_Xi] at hs
  have := each 0
  have := each 1
  have := each 2
  omega

theorem sparse_axes (h : Double L) (ha : C L 0 = 0) :
    (C L 1 = 5 → 2*(d-2) ≤ C L 2) ∧ (C L 1 = 7 → d-3 ≤ C L 2) := by
  have hc (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih]; omega
  let active (i : Fin d) := if Xi L i = 0 then 0 else 1
  let blank (i : Fin d) := if Xi L i = 0 then 1 else 0
  have hs := sumI_mono (fun i => show 2*active i ≤ Xi L i by
    have := Xi_no_one h ha i
    unfold active; split <;> omega)
  rw [sumI_mul,sum_Xi] at hs
  have hn : sumI blank + sumI active = d := by
    rw [← sumI_add]
    refine Eq.trans ?_ (hc d)
    apply congrArg sumI
    funext i
    unfold blank active; split <;> rfl
  have total := fee_total h ha
  constructor
  · intro he
    have hb := sumI_mono (fun i => show 2*blank i ≤ sumI (fee L i) by
      unfold blank; split
      · next e => have := fee_row h ha i e; omega
      · omega)
    rw [sumI_mul] at hb
    omega
  · intro he
    have hb := sumI_mono (fun i => show blank i ≤ sumI (fee L i) by
      unfold blank; split
      · next e => have := fee_row h ha i e; omega
      · omega)
    omega

end Ternary.Joint
