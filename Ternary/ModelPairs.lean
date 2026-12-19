import Ternary.JointModel

/-!
# An isolated rank-two neighbour forced by one seven-section

When the three rank-one totals sum to thirteen and one is seven, the
others must each be three and supported in just one direction. Every
noncentral neighbour needs to appear in one of these latter sections.
-/
namespace Ternary.Joint
open Lower Chart
variable {d : Nat}

private theorem two_le {i j : Fin d} (e : i ≠ j) (p : Fin d → Nat) :
    p i + p j ≤ sumI p := by
  have h := sumI_mono (fun k => show
      p i * (if k=i then 1 else 0) + p j * (if k=j then 1 else 0) ≤ p k by
    by_cases h : k=i
    · simp [h,e]
    · by_cases t : k=j
      · simp [t,Ne.symm e]
      · simp [h,t])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h

private theorem small_sections {q : Fin 3 → Nat} {v : Fin 3}
    (total : sum3 q = 13) (h : ∀ a, 3 ≤ q a) (hv : q v = 7)
    (a : Fin 3) (e : a ≠ v) : q a = 3 := by
  have := h 0
  have := h 1
  have := h 2
  rw [sum3] at total
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

private theorem column {p : Fin 3 → Nat} {v : Fin 3} {n : Nat}
    (cap : p v ≤ n) (all : sum3 p = 2*n) (zero : ∀ a, a ≠ v → p a = 0) : n=0 := by
  rw [sum3] at all
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
  · have := zero 1 (by decide)
    have := zero 2 (by decide)
    omega
  · have := zero 0 (by decide)
    have := zero 2 (by decide)
    omega
  · have := zero 0 (by decide)
    have := zero 1 (by decide)
    omega

private theorem main_pairs {L : List (Box d)} {s i : Fin d} {v : Fin 3}
    (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hs : Xi L s = 3) (hi : Xi L i = 0) (hne : i ≠ s)
    (his : Xij L i s = 0) (ht : sumI (Xij L i) = 5)
    (hv : sumI (fun k => Y L i k v) = 7) :
    ∃ j, j ≠ s ∧ j ≠ i ∧ Xij L i j = 5 ∧ Y L i j v = 4 ∧ Y L i s v = 3 := by
  have off (k : Fin d) (hk : k ≠ s) : Xi L k = 0 := by
    have he := two_le hk (Xi L)
    rw [sum_Xi,hb] at he
    omega
  have cap (k : Fin d) (w : Fin 3) : Y L i k w ≤ Xi L k + Xij L i k := by
    by_cases e : i=k
    · simp [Y,e,total_const]
    · exact Y_cap L i k e w
  have mass (k : Fin d) : sum3 (Y L i k) = Xi L k + 2*Xij L i k := by
    by_cases e : i=k
    · subst k; simp [sum3,Y,total_const,hi,Xij]
    · exact Y_sum L i k e
  let q := fun w => sumI (fun k => Y L i k w)
  have tot : sum3 q = 13 := by
    have e := congrArg sumI (funext mass)
    simp only [sum3,sumI_add,sumI_mul,sum_Xi,hb,ht] at e
    exact e
  have unit (w : Fin 3) : ∃ k, 3 ≤ Y L i k w := by
    obtain ⟨k,hk⟩ := find_odd _ (odd_row h ha i hi w)
    have := Y_ne_one h ha i hi k w
    exact ⟨k, by omega⟩
  have low (w : Fin 3) : 3 ≤ q w := by
    obtain ⟨k,hk⟩ := unit w
    exact Nat.le_trans hk (sumI_ge (fun l => Y L i l w) k)
  obtain ⟨j,ij,hj,_⟩ := target h ha hs off i hne
  have js : j ≠ s := by intro e; subst j; omega
  have clear (k : Fin d) (kj : k ≠ j) : Xij L i k = 0 := by
    by_cases ks : k=s
    · rw [ks,his]
    have x := off k ks
    have t := two_le kj (Xij L i)
    have u := mass k
    rw [x,Nat.zero_add] at u
    refine column (v:=v) (by have := cap k v; omega) u ?_
    intro w wv
    obtain ⟨l,hl⟩ := unit w
    have kl : k ≠ l := by
      intro e
      subst l
      have := cap k w
      omega
    have tw := small_sections tot low hv w wv
    have hk := two_le kl (fun r => Y L i r w)
    change Y L i k w + Y L i l w ≤ q w at hk
    omega
  have xj : Xij L i j = 5 := by
    have e : Xij L i = fun k => Xij L i j * (if k=j then 1 else 0) := by
      funext k
      by_cases eq : k=j
      · simp [eq]
      · simp [eq,clear k eq]
    rw [e,sumI_mul,sumI_delta,Nat.mul_one] at ht
    exact ht
  have y : Y L i j v + Y L i s v = 7 := by
    have e : (fun k => Y L i k v) = fun k =>
        Y L i j v * (if k=j then 1 else 0) + Y L i s v * (if k=s then 1 else 0) := by
      funext k
      by_cases kj : k=j
      · simp [kj,js]
      by_cases ks : k=s
      · simp [ks,Ne.symm js]
      have u := cap k v
      rw [off k ks,clear k kj] at u
      simp [kj,ks,show Y L i k v = 0 by omega]
    rw [e,sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one] at hv
    exact hv
  have ys : Y L i s v = 3 := by
    have := off j js
    have := cap j v
    have u := mass s
    rw [sum3,hs,his] at u
    have := Y_ne_one h ha i hi s 0
    have := Y_ne_one h ha i hi s 1
    have := Y_ne_one h ha i hi s 2
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  exact ⟨j,js,Ne.symm ij,xj,by omega,ys⟩

theorem model_pairs {L : List (Box 9)} {s i : Fin 9} {v : Fin 3}
    (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hs : Xi L s = 3) (hi : Xi L i = 0) (hne : i ≠ s)
    (his : Xij L i s = 0) (ht : sumI (Xij L i) = 5)
    (hv : C (restrictList L i v) 1 = 7) :
    ∃ j, j ≠ s ∧ j ≠ i ∧ Xij L i j = 5 ∧ Y L i j v = 4 ∧ Y L i s v = 3 :=
  main_pairs (v:=v) h ha hb hs hi hne his ht (by rw [sumY,hv])

end Ternary.Joint
