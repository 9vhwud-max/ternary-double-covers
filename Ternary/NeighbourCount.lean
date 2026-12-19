import Ternary.SevenStar

/-! Counting distinct neighbours turns incidence constraints on the
three sections into a joint bound, even without a tight budget at any
individual section. -/
namespace Ternary.Joint
open Lower Chart

def neighbours (L : List (Box 8)) (j : Fin 8) :=
  sumI (fun k => if Xij L j k = 0 then 0 else 1)

private theorem two_cost {d : Nat} {i j : Fin d} (h : i ≠ j) (f : Fin d → Nat) :
    f i + f j ≤ sumI f := by
  have h' := sumI_mono (fun k => show
      f i * (if k=i then 1 else 0) + f j * (if k=j then 1 else 0) ≤ f k by
    by_cases e : k=i
    · simp [e,h]
    · by_cases t : k=j
      · simp [t,Ne.symm h]
      · simp [e,t])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h'

theorem small_count {L : List (Box 8)} (h : Double L) (ha : C L 0 = 0)
    (hb : C L 1 = 3) {j : Fin 8} (hj : Xi L j = 3) :
    14 + neighbours L j ≤ C L 2 := by
  classical
  have off (i : Fin 8) (hi : i ≠ j) : Xi L i = 0 := by
    have he := two_cost hi (Xi L)
    rw [sum_Xi,hb] at he
    omega
  let extra := fun i => if Xij L j i = 0 then 0 else 1
  have row (i : Fin 8) :
      2 + extra i ≤ 2*(if i=j then 1 else 0) + sumI (fee L i) := by
    by_cases hi : i = j
    · subst i; simp [extra,Xij]
    rw [ite_eq_right hi, Nat.mul_zero, Nat.zero_add]
    have h0 := off i hi
    have pay : fee L i j = Xij L j i := by simp [fee,h0,hj,Xij_symm L j i]
    obtain ⟨k,_,hk,hk'⟩ := target h ha hj off i hi
    by_cases t : k=j
    · subst k
      have ht := sumI_ge (fee L i) j
      rw [Xij_symm] at hk
      unfold extra
      split <;> omega
    · have ht := two_cost t (fee L i)
      have he : fee L i k = 2 := by simp [fee,h0,off k t,hk' t]
      unfold extra
      split <;> omega
  have sum := sumI_mono row
  rw [sumI_add,sumI_add,sumI_mul,sumI_delta,show sumI (fun _ : Fin 8 => 2) = 16 by decide] at sum
  have tot := fee_total h ha
  change 14 + sumI extra ≤ C L 2
  omega

theorem large_count {L : List (Box 8)} (h : Double L) (ha : C L 0 = 0)
    (hb : C L 1 = 7) {j s : Fin 8} (hne : j ≠ s)
    (hj : Xi L j = 4) (hs : Xi L s = 3) :
    12 ≤ C L 2 + neighbours L j := by
  have row (i : Fin 8) :
      2 ≤ sumI (fee L i) + (if Xij L j i = 0 then 0 else 1) +
        2*(if i=j then 1 else 0) + 2*(if i=s then 1 else 0) := by
    by_cases ij : i=j
    · rw [ite_eq_left ij]; omega
    by_cases is' : i=s
    · rw [ite_eq_left is']; omega
    have hz : Xi L i = 0 := by
      have h' := sumI_mono (fun k => show
          4*(if k=j then 1 else 0) + 3*(if k=s then 1 else 0) +
            Xi L i*(if k=i then 1 else 0) ≤ Xi L k by
        by_cases e : k=j
        · simp [e,hne,Ne.symm ij,hj]
        by_cases f : k=s
        · simp [f,Ne.symm hne,Ne.symm is',hs]
        by_cases g : k=i
        · simp [g,ij,is']
        simp [e,f,g])
      simp only [sumI_add,sumI_mul,sumI_delta,sum_Xi,hb] at h'
      omega
    have := fee_row h ha i hz
    have := star_pay h ha hb hne hj hs i ij is'
    rw [ite_eq_right ij,ite_eq_right is']
    split <;> omega
  have sum := sumI_mono row
  rw [show sumI (fun _ : Fin 8 => 2) = 16 by decide] at sum
  simp only [sumI_add,sumI_mul,sumI_delta] at sum
  have := fee_total h ha
  unfold neighbours
  omega

end Ternary.Joint
