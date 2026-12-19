import Ternary.ModelPairs

/-!
# Rank-two rigidity in small neighbouring sections

A star at rank one in dimension eight leaves seven blank directions.
With rank-two budget fifteen there is room for only one blank to pay
a surcharge for an edge to the centre.
-/
namespace Ternary.Joint
open Lower Chart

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

theorem small_child {L : List (Box 8)} (h : Double L) (ha : C L 0 = 0)
    (hb : C L 1 = 3) (hc : C L 2 = 15) {j : Fin 8} (hj : Xi L j = 3) :
    ∃ k, ∀ l, l ≠ k → Xij L j l = 0 := by
  classical
  have off (i : Fin 8) (hi : i ≠ j) : Xi L i = 0 := by
    have he := two_cost hi (Xi L)
    rw [sum_Xi,hb] at he
    omega
  let extra := fun i => min 1 (Xij L j i)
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
      omega
    · have ht := two_cost t (fee L i)
      have he : fee L i k = 2 := by simp [fee,h0,off k t,hk' t]
      unfold extra
      omega
  have sum := sumI_mono row
  rw [sumI_add,sumI_add,sumI_mul,sumI_delta,show sumI (fun _ : Fin 8 => 2) = 16 by decide] at sum
  have tot := fee_total h ha
  by_cases e : ∃ k, Xij L j k ≠ 0
  · obtain ⟨k,hk⟩ := e
    refine ⟨k,?_⟩
    intro l hl
    have hl' := two_cost hl extra
    change min 1 (Xij L j l) + min 1 (Xij L j k) ≤ sumI extra at hl'
    omega
  · exact ⟨j,fun l _ => Classical.byContradiction (fun hl => e ⟨l,hl⟩)⟩

private theorem two_other {q y : Fin 3 → Nat} {v w : Fin 3}
    (ne : w ≠ v) (hq : sum3 q = 13) (hy : sum3 y = 10)
    (qv : q v = 7) (yv : y v = 4) (low : ∀ a, 3 ≤ q a)
    (high : ∀ a, y a ≤ q a) : q w = 3 ∧ y w = 3 := by
  have := low 0
  have := low 1
  have := low 2
  have := high 0
  have := high 1
  have := high 2
  rw [sum3] at hq hy
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega

theorem other_child {L : List (Box 9)} {i j s : Fin 9} {v w : Fin 3}
    (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hs : Xi L s = 3) (hi : Xi L i = 0) (hne : i ≠ s)
    (his : Xij L i s = 0) (ht : sumI (Xij L i) = 5)
    (hv : C (restrictList L i v) 1 = 7) (hw : w ≠ v) (hj : Xij L i j = 5) :
    C (restrictList L i w) 1 = 3 ∧ Y L i j w = 3 := by
  obtain ⟨k,ks,ki,hk,hy,_⟩ := model_pairs h ha hb hs hi hne his ht hv
  have eq : k = j := by
    by_cases e : k=j
    · exact e
    have := two_cost e (Xij L i)
    omega
  subst k
  have hj0 : Xi L j = 0 := by
    have he := two_cost ks (Xi L)
    rw [sum_Xi,hb] at he
    omega
  have mass (k : Fin 9) : sum3 (Y L i k) = Xi L k + 2*Xij L i k := by
    by_cases e : i=k
    · subst k; simp [sum3,Y,total_const,hi,Xij]
    · exact Y_sum L i k e
  let q := fun a => sumI (fun k => Y L i k a)
  have tot : sum3 q = 13 := by
    have e := congrArg sumI (funext mass)
    simp only [sum3,sumI_add,sumI_mul,sum_Xi,hb,ht] at e
    exact e
  have low (a : Fin 3) : 3 ≤ q a := by
    obtain ⟨k,hk⟩ := find_odd _ (odd_row h ha i hi a)
    have := Y_ne_one h ha i hi k a
    exact Nat.le_trans (show 3 ≤ Y L i k a by omega) (sumI_ge (fun l => Y L i l a) k)
  have t : sum3 (Y L i j) = 10 := by rw [mass,hj0,hj]
  rw [← sumY] at hv ⊢
  exact two_other hw tot t hv hy low (fun a => sumI_ge (fun k => Y L i k a) j)

end Ternary.Joint
