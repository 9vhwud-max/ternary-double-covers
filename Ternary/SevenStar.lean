import Ternary.SevenAxes

/-!
# A four-plus-three split forces a star on five blank directions

A blank row charged at most one cannot avoid the direction of weight
four. Otherwise its counts in that direction are all even and the
other active direction would have to serve all three letters alone.
-/
namespace Ternary.Joint
open Lower Chart

variable {d : Nat} {L : List (Box d)} {j s : Fin d}

private theorem remaining (hb : C L 1 = 7) (hne : j ≠ s)
    (hj : Xi L j = 4) (hs : Xi L s = 3) (i : Fin d) (ij : i ≠ j) (is' : i ≠ s) :
    Xi L i = 0 := by
  have h := sumI_mono (fun k => show
      4*(if k=j then 1 else 0) + 3*(if k=s then 1 else 0) +
        Xi L i*(if k=i then 1 else 0) ≤ Xi L k by
    by_cases e : k=j
    · simp [e,hne,Ne.symm ij,hj]
    by_cases f : k=s
    · simp [f,Ne.symm hne,Ne.symm is',hs]
    by_cases g : k=i
    · simp [g,ij,is']
    simp [e,f,g])
  simp only [sumI_add,sumI_mul,sumI_delta,sum_Xi,hb] at h
  omega

theorem star_pay (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 7)
    (hne : j ≠ s) (hj : Xi L j = 4) (hs : Xi L s = 3)
    (i : Fin d) (ij : i ≠ j) (is' : i ≠ s) :
    2 ≤ sumI (fee L i) + Xij L j i := by
  classical
  have hi := remaining hb hne hj hs i ij is'
  have row := fee_row h ha i hi
  apply Nat.le_of_not_gt
  intro cheap
  have edge : Xij L i j = 0 := by rw [Xij_symm]; omega
  have sum := Y_sum L i j ij
  rw [sum3,hj,edge] at sum
  have odd (v : Fin 3) : Y L i j v % 2 ≠ 1 := by
    have := Y_ne_one h ha i hi j 0
    have := Y_ne_one h ha i hi j 1
    have := Y_ne_one h ha i hi j 2
    have : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  have at_s (v : Fin 3) : 3 ≤ Y L i s v := by
    obtain ⟨k,hk⟩ := find_odd _ (odd_row h ha i hi v)
    have kj : k ≠ j := by intro e; subst k; exact odd v hk
    by_cases ks : k=s
    · subst k
      have := Y_ne_one h ha i hi s v
      omega
    have hz := remaining hb hne hj hs k kj ks
    have arr : arrow L i k := ⟨v,hk⟩
    have he : fee L i k = 2 := by simp [fee,hi,hz,arr]
    have := sumI_ge (fee L i) k
    omega
  have f : fee L i s = Xij L i s := by simp [fee,hi,hs]
  have := sumI_ge (fee L i) s
  have ys := Y_sum L i s is'
  rw [sum3,hs] at ys
  have := at_s 0
  have := at_s 1
  have := at_s 2
  omega

theorem seven_star {L : List (Box 8)} (h : Double L) (ha : C L 0 = 0)
    (hb : C L 1 = 7) (hc : C L 2 = 7) {j s : Fin 8} (hne : j ≠ s)
    (hj : Xi L j = 4) (hs : Xi L s = 3) :
    5 ≤ sumI (fun k => if k=s then 0 else Xij L j k) := by
  have he := sumI_mono (fun k => show
      2 ≤ sumI (fee L k) + (if k=s then 0 else Xij L j k) +
          2*(if k=j then 1 else 0) + 2*(if k=s then 1 else 0) by
    by_cases a : k=j
    · rw [ite_eq_left a]; omega
    by_cases b : k=s
    · rw [ite_eq_left b,ite_eq_left b]; omega
    simpa [a,b] using star_pay h ha hb hne hj hs k a b)
  rw [show sumI (fun _ : Fin 8 => 2) = 16 by rfl] at he
  simp only [sumI_add,sumI_mul,sumI_delta] at he
  have := fee_total h ha
  omega

end Ternary.Joint
