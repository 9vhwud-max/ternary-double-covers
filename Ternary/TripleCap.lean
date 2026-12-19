import Ternary.JointParity

/-! A rank-three support can contain at most one edge of a matching. -/
namespace Ternary.Joint
open Lower Chart

def off3 (L : List (Box 9)) (i j s : Fin 9) :=
  total L (fun b => if pairs b = 3 then
    isPair (axis b i) * isPair (axis b j) * (1-isPair (axis b s)) else 0)

def deg3 (L : List (Box 9)) (s : Fin 9) :=
  total L (fun b => if pairs b = 3 then isPair (axis b s) else 0)

private theorem at_most_one (u : Fin 9 → Nat) (hb : ∀ i, u i ≤ 1) (hs : sumI u = 3)
    (s : Fin 9) (f : Fin 9 → Fin 9)
    (hf : ∀ i, i ≠ s → f i ≠ i ∧ f i ≠ s ∧ f (f i) = i) :
    sumI (fun i => if i=s then 0 else u i * u (f i)) ≤ 2 := by
  by_cases hx : ∃ i, i ≠ s ∧ u i * u (f i) ≠ 0
  · obtain ⟨i,hi,hu⟩ := hx
    obtain ⟨hfi,_,hii⟩ := hf i hi
    have bound (j : Fin 9) :
        (if j=s then 0 else u j * u (f j)) ≤
          (if j=i then 1 else 0) + (if j=f i then 1 else 0) := by
      have ble : u j * u (f j) ≤ 1 := Nat.mul_le_mul (hb j) (hb (f j))
      by_cases hj : j=s
      · simp [hj]
      by_cases hji : j=i
      · rw [ite_eq_right hj,ite_eq_left hji]; omega
      by_cases hjf : j=f i
      · rw [ite_eq_right hj,ite_eq_left hjf]; omega
      by_cases hv : u j * u (f j) = 0
      · simp [hj,hv]
      obtain ⟨hfj,_,hjj⟩ := hf j hj
      have ne : f j ≠ i := by intro e; rw [e] at hjj; exact hjf hjj.symm
      have nf : f j ≠ f i := by intro e; rw [e,hii] at hjj; exact hji hjj.symm
      have ui : 1 ≤ u i := Nat.pos_of_ne_zero (fun e => hu (by rw [e,Nat.zero_mul]))
      have ufi : 1 ≤ u (f i) := Nat.pos_of_ne_zero (fun e => hu (by rw [e,Nat.mul_zero]))
      have uj : 1 ≤ u j := Nat.pos_of_ne_zero (fun e => hv (by rw [e,Nat.zero_mul]))
      have ufj : 1 ≤ u (f j) := Nat.pos_of_ne_zero (fun e => hv (by rw [e,Nat.mul_zero]))
      have bad := sumI_mono (fun k => show
          (if k=i then 1 else 0) + (if k=f i then 1 else 0) +
          (if k=j then 1 else 0) + (if k=f j then 1 else 0) ≤ u k by
        by_cases e : k=i
        · simpa [e,Ne.symm hfi,Ne.symm hji,Ne.symm ne] using ui
        by_cases a : k=f i
        · simpa [a,hfi,Ne.symm hjf,Ne.symm nf] using ufi
        by_cases b : k=j
        · simpa [b,hji,hjf,Ne.symm hfj] using uj
        by_cases c : k=f j
        · simpa [c,ne,nf,hfj] using ufj
        simp [e,a,b,c])
      simp only [sumI_add,sumI_delta,hs] at bad
      omega
    have h := sumI_mono bound
    rwa [sumI_add,sumI_delta,sumI_delta] at h
  · have hz : (fun i => if i=s then 0 else u i * u (f i)) = fun _ => 0 := by
      funext i; split
      · rfl
      · next hi => exact Classical.byContradiction fun he => hx ⟨i,hi,he⟩
    rw [hz, sumI_zero]; omega

theorem triple_cap (L : List (Box 9)) (s : Fin 9) (f : Fin 9 → Fin 9)
    (hf : ∀ i, i ≠ s → f i ≠ i ∧ f i ≠ s ∧ f (f i) = i) :
    sumI (fun i => if i=s then 0 else off3 L i (f i) s) ≤ 2*(C L 3 - deg3 L s) := by
  suffices sumI (fun i => if i=s then 0 else off3 L i (f i) s) + 2*deg3 L s ≤ 2*C L 3 by omega
  let w (i : Fin 9) (b : Box 9) := if i=s then 0 else if pairs b=3 then
    isPair (axis b i) * isPair (axis b (f i)) * (1-isPair (axis b s)) else 0
  have he : (fun i => if i=s then 0 else off3 L i (f i) s) = fun i => total L (w i) := by
    funext i; by_cases h : i=s <;> simp [w,h,total_const,off3]
  unfold deg3 C
  rw [he,sumI_swap,← total_scale,← total_scale,← total_plus]
  apply total_le
  intro b _
  by_cases hr : pairs b = 3
  · have hu (i : Fin 9) : isPair (axis b i) ≤ 1 := by cases axis b i <;> simp [isPair]
    have hs : sumI (fun i => isPair (axis b i)) = 3 := by rw [sumI_pairs,hr]
    have h := at_most_one _ hu hs s f hf
    rcases show isPair (axis b s) = 0 ∨ isPair (axis b s) = 1 by have := hu s; omega with hx|hx
    · simpa [w,hr,hx] using h
    · simp [w,hr,hx,sumI_zero]
  · simp [w,hr,sumI_zero]

end Ternary.Joint
