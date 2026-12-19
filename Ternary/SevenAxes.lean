import Ternary.SparseAxes
import Ternary.EightJoint

/-!
# Seven rank-one boxes

The presence of a count of two forces every blank direction to pay
twice. Otherwise there are at most two active directions, and volume
modulo eight gives one additional unit in the unconditional estimate.
-/
namespace Ternary.Joint
open Lower Chart
variable {d : Nat} {L : List (Box d)}

private theorem pair_le {i j : Fin d} (e : i ≠ j) (f : Fin d → Nat) :
    f i + f j ≤ sumI f := by
  have h := sumI_mono (fun k => show
      f i * (if k=i then 1 else 0) + f j * (if k=j then 1 else 0) ≤ f k by
    by_cases h : k=i
    · simp [h,e]
    · by_cases t : k=j
      · simp [t,Ne.symm e]
      · simp [h,t])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h

private theorem row_two (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 7)
    {j : Fin d} (hj : Xi L j = 2) (i : Fin d) (hi : Xi L i = 0) :
    2 ≤ sumI (fee L i) := by
  classical
  apply Nat.le_of_not_gt
  intro ht
  let g (v : Fin 3) (k : Fin d) := if Xi L k = 0 then 0 else Y L i k v
  have ge (v : Fin 3) : 3 ≤ sumI (g v) ∧ (Y L i j v = 2 → 5 ≤ sumI (g v)) := by
    obtain ⟨k,hk⟩ := find_odd _ (odd_row h ha i hi v)
    have hk' : Xi L k ≠ 0 := by
      intro e
      have a : arrow L i k := ⟨v,hk⟩
      have p := sumI_ge (fee L i) k
      have : fee L i k = 2 := by simp [fee,hi,e,a]
      omega
    have u : 3 ≤ g v k := by
      have := Y_ne_one h ha i hi k v
      simp only [g,hk',ite_false]
      omega
    refine ⟨Nat.le_trans u (sumI_ge (g v) k),?_⟩
    intro hv
    have kj : k ≠ j := by intro e; subst k; omega
    have p := pair_le kj (g v)
    have : g v j = 2 := by simp [g,hj,hv]
    omega
  have row (k : Fin d) :
      g 0 k + g 1 k + g 2 k ≤ Xi L k + 2*fee L i k := by
    by_cases hk : Xi L k = 0
    · simp [g,hk]
    · have hn : i ≠ k := by intro e; subst k; contradiction
      simp only [g,hk,ite_false,fee,hi,ite_true]
      exact Nat.le_of_eq (Y_sum L i k hn)
  have hs := sumI_mono row
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sum_Xi,hb] at hs
  have le := sumI_ge (fee L i) j
  have ef : fee L i j = Xij L i j := by simp [fee,hi,hj]
  rw [ef] at le
  have ne : i ≠ j := by intro e; subst j; omega
  have sm := Y_sum L i j ne
  rw [sum3,hj] at sm
  have := Y_ne_one h ha i hi j 0
  have := Y_ne_one h ha i hi j 1
  have := Y_ne_one h ha i hi j 2
  have := Y_cap L i j ne 0
  have := Y_cap L i j ne 1
  have := Y_cap L i j ne 2
  have := ge 0
  have := ge 1
  have := ge 2
  omega

private def blank (L : List (Box d)) (i : Fin d) := if Xi L i = 0 then 1 else 0

private theorem count_blank (hb : C L 1 = 7)
    (n : Nat) (hn : ∀ i, Xi L i ≠ 0 → n ≤ Xi L i) :
    n*d ≤ 7+n*sumI (blank L) := by
  have hc (m : Nat) : sumI (fun _ : Fin m => n) = n*m := by
    induction m <;> simp_all [sumI,Nat.mul_succ,Nat.add_comm]
  have ht := sumI_mono (fun i => show n ≤ Xi L i + n*blank L i by
    by_cases e : Xi L i = 0
    · simp [e,blank]
    · simpa [blank,e] using hn i e)
  rw [hc,sumI_add,sumI_mul,sum_Xi,hb] at ht
  exact ht

theorem seven_two (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 7)
    {j : Fin d} (hj : Xi L j = 2) : 2*(d-3) ≤ C L 2 := by
  have u := count_blank hb 2 (fun i hi => by have := Xi_no_one h ha i; omega)
  have v := sumI_mono (fun i => show 2*blank L i ≤ sumI (fee L i) by
    unfold blank
    split
    · next e => exact row_two h ha hb hj i e
    · omega)
  rw [sumI_mul] at v
  have := fee_total h ha
  omega

private theorem seven_low (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 7)
    (hd : 4 ≤ d) : d-2 ≤ C L 2 := by
  by_cases e : ∃ i, Xi L i = 2
  · obtain ⟨i,hi⟩ := e
    have := seven_two h ha hb hi
    omega
  have u := count_blank hb 3 (fun i hi => by
    have := Xi_no_one h ha i
    have : Xi L i ≠ 2 := fun h => e ⟨i,h⟩
    omega)
  have v := sumI_mono (fun i => show blank L i ≤ sumI (fee L i) by
    unfold blank
    split
    · next e => have := fee_row h ha i e; omega
    · omega)
  have := fee_total h ha
  omega

theorem seven_axes (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 7)
    (hd : 4 ≤ d) : d-1 ≤ C L 2 := by
  have mod4 (n : Nat) : 3^n % 4 = 1+2*(n%2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_mod,ih]
      omega
  have := seven_low h ha hb hd
  obtain ⟨m,hm⟩ := volume_low h
  have := mod4 d
  omega

private def debit (L : List (Box d)) (i j : Fin d) :=
  if Xi L i = 0 then (if Xi L j = 0 then Xij L i j else 2*Xij L i j) else 0

private theorem cost_total (L : List (Box d)) :
    sumI (fun i => sumI (debit L i)) ≤ 2*C L 2 := by
  have trans {m n : Nat} (a : Fin m → Fin n → Nat) :
      sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
    induction m with
    | zero => simp [sumI,sumI_zero]
    | succ m ih =>
      rw [sumI,ih (fun i => a i.succ)]
      conv => rhs; arg 1; ext j; rw [sumI]
      rw [sumI_add]
  have pair (i j : Fin d) : debit L i j + debit L j i ≤ 2*Xij L i j := by
    unfold debit
    rw [Xij_symm L j i]
    split <;> split <;> omega
  have he := sumI_mono (fun i => sumI_mono (pair i))
  simp only [sumI_add,← trans (debit L),sumI_mul,sum_Xij] at he
  omega

private theorem letters {L : List (Box 8)} (h : Double L) (ha : C L 0 = 2)
    {i : Fin 8} (hi : Xi L i = 0) :
    ∃ v w, v ≠ w ∧ (∃ j, i ≠ j ∧ 3 ≤ Y L i j v) ∧ (∃ k, i ≠ k ∧ 3 ≤ Y L i k w) := by
  let A (v : Fin 3) := restrictList L i v
  have ep (v : Fin 3) : C (A v) 0 % 2 = 0 := by
    rw [← freq_zero]
    exact even (restrict_double h i v)
  have find (v : Fin 3) (hz : C (A v) 0 = 0) :
      ∃ j, i ≠ j ∧ 3 ≤ Y L i j v := by
    have hv := restrict_double h i v
    obtain ⟨m,hm⟩ := volume_low hv
    have hy : sumI (fun j => Y L i j v) % 2 = 1 := by
      rw [sumY]
      unfold A at hz
      omega
    obtain ⟨j,hj⟩ := find_odd _ hy
    have ne : i ≠ j := by intro e; subst j; simp [Y,total_const] at hj
    obtain ⟨k,hk⟩ := two_cut L i j ne v
    have : Y L i j v ≠ 1 := by rw [hk]; exact Xi_no_one hv hz k
    exact ⟨j,ne,by omega⟩
  have ht : C (A 0) 0 + C (A 1) 0 + C (A 2) 0 = 2 := by
    have hs := together L i (zero 7)
    simp only [zero_eq,freq_zero,freq_one,ha,hi,sum3] at hs
    exact hs.symm
  have := ep 0
  have := ep 1
  have := ep 2
  by_cases h0 : C (A 0) 0 = 0
  · by_cases h1 : C (A 1) 0 = 0
    · exact ⟨0,1,by decide,find 0 h0, find 1 h1⟩
    · exact ⟨0,2,by decide,find 0 h0, find 2 (by omega)⟩
  · exact ⟨1,2,by decide,find 1 (by omega),find 2 (by omega)⟩

private theorem debit_row {L : List (Box 8)} (h : Double L) (ha : C L 0 = 2)
    (hb : C L 1 = 4) {i : Fin 8} (hi : Xi L i = 0) :
    2 ≤ sumI (debit L i) ∧ ((∀ j, Xi L j ≤ 1) → 3 ≤ sumI (debit L i)) := by
  obtain ⟨v,w,vw,⟨j,ij,hj⟩,⟨k,ik,hk⟩⟩ := letters h ha hi
  have p := Y_cap L i j ij v
  have q := Y_cap L i k ik w
  have r := sumI_ge (debit L i) j
  have t := sumI_ge (debit L i) k
  have row (a : Fin 8) : debit L i a =
      if Xi L a=0 then Xij L i a else 2*Xij L i a := by simp [debit,hi]
  rw [row] at r t
  constructor
  · apply Nat.le_of_not_gt
    intro ht
    have ej : Xij L i j = 0 := by split at r <;> omega
    have ek : Xij L i k = 0 := by split at t <;> omega
    by_cases e : j=k
    · subst k
      have hy := Y_sum L i j ij
      have eu : sum3 (Y L i j) = sumI (Y L i j) := by
        simp [sum3,sumI]; omega
      rw [eu] at hy
      have := pair_le vw (Y L i j)
      have := sumI_ge (Xi L) j
      rw [sum_Xi] at this
      omega
    · have := pair_le e (Xi L)
      rw [sum_Xi] at this
      omega
  · intro e
    have := e j
    split at r <;> omega

theorem two_four {L : List (Box 8)} (h : Double L) (ha : C L 0 = 2)
    (hb : C L 1 = 4) : 6 ≤ C L 2 := by
  have cost := cost_total L
  have n : 4 + sumI (blank L) ≥ 8 := by
    have ht := sumI_mono (fun i => show 1 ≤ Xi L i + blank L i by
      unfold blank; split <;> omega)
    rw [sumI_add,sum_Xi,hb,show sumI (fun _ : Fin 8 => 1) = 8 by rfl] at ht
    exact ht
  by_cases e : ∀ j, Xi L j ≤ 1
  · have ht := sumI_mono (fun i => show 3*blank L i ≤ sumI (debit L i) by
      unfold blank; split
      · next he => exact (debit_row h ha hb he).2 e
      · omega)
    rw [sumI_mul] at ht
    omega
  · have ex : ∃ j, 2 ≤ Xi L j := by
      apply Classical.byContradiction
      intro he
      exact e (fun j => Nat.le_of_not_gt (fun hj => he ⟨j,hj⟩))
    obtain ⟨j,hj⟩ := ex
    have ht := sumI_mono (fun i => show 1 + (if i=j then 1 else 0) ≤ Xi L i + blank L i by
      by_cases ne : i=j
      · subst i; simp; omega
      · rw [ite_eq_right ne]
        unfold blank; split <;> omega)
    rw [sumI_add,sumI_add,sumI_delta,sum_Xi,hb,show sumI (fun _ : Fin 8 => 1) = 8 by rfl] at ht
    have hu := sumI_mono (fun i => show 2*blank L i ≤ sumI (debit L i) by
      unfold blank; split
      · next he => exact (debit_row h ha hb he).1
      · omega)
    rw [sumI_mul] at hu
    obtain ⟨m,hm⟩ := volume_low h
    omega

end Ternary.Joint
