import Ternary.FiberPairBase

/-! Three size-five fibers already contradict the pairwise intersection
cap of one on eleven word occurrences. -/
namespace Ternary.FiberPair
open Lower Chart

private def oneAt (i : Nat) (u : Fin 3) (p : W) := if p i = u then 1 else 0

private theorem oneAt_sum (L : Fam) (i : Nat) (u : Fin 3) :
    total L (oneAt i u) = size L i u := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    unfold size part at *
    by_cases e : p i = u <;> simp [oneAt,e,ih,Nat.add_comm] at *

private theorem twoAt_sum (L : Fam) (i j : Nat) (u v : Fin 3) :
    total L (fun p => oneAt i u p * oneAt j v p) = size (part L i u) j v := by
  rw [←oneAt_sum]
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [total_cons,ih]
    by_cases e : p i = u <;> simp [oneAt,part,e]

theorem noFourFives {I : Ax} {L : Fam} (hm : L.length = 11) (hd : I.Nodup)
    (he : I.length = 4) (hh : ∀ i ∈ I, ∃ v, size L i v = 5)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u v, size L i u = 5 → size L j v = 5 →
      size (part L i u) j v ≤ 1) : False := by
  obtain ⟨i,j,k,R,rfl⟩ : ∃ i j k R, I = i::j::k::R := by
    cases I with
    | nil => simp at he
    | cons i I =>
      cases I with
      | nil => simp at he
      | cons j I =>
        cases I with
        | nil => simp at he
        | cons k R => exact ⟨i,j,k,R,rfl⟩
  have hi : i ∈ i::j::k::R := by simp
  have hj : j ∈ i::j::k::R := by simp
  have hk : k ∈ i::j::k::R := by simp
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  obtain ⟨u,hu⟩ := hh i hi
  obtain ⟨v,hv⟩ := hh j hj
  obtain ⟨w,hw⟩ := hh k hk
  have := hcross i hi j hj hd.1.1 u v hu hv
  have := hcross i hi k hk hd.1.2.1 u w hu hw
  have := hcross j hj k hk hd.2.1.1 v w hv hw
  have row (p : W) (_ : p ∈ L) :
      oneAt i u p + oneAt j v p + oneAt k w p ≤
      1 + oneAt i u p * oneAt j v p + oneAt i u p * oneAt k w p +
        oneAt j v p * oneAt k w p := by
    unfold oneAt; split <;> split <;> split <;> decide
  have e := total_le L _ _ row
  simp only [total_plus,oneAt_sum,twoAt_sum,total_const,hm] at e
  omega


/-- At most one of five axes can have a class of size two. After
discarding it the four remaining axes must have type (3,3,5). -/
theorem noEleven {I : Ax} {L : Fam} (hd : I.Nodup) (he : I.length = 5)
    (hm : L.length = 11) (hh : ∀ i ∈ I, ∀ u, 2 ≤ size L i u)
    (h2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u v, size L i u = 2 → 3 ≤ size L j v)
    (h344 : ∀ i ∈ I, (∀ u, 3 ≤ size L i u ∧ size L i u ≤ 4) → False)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∀ u, 3 ≤ size L i u) →
      (∀ v, 3 ≤ size L j v) → ∀ u v, size L i u = 5 → size L j v = 5 →
      size (part L i u) j v ≤ 1) : False := by
  obtain ⟨a,ha,clean⟩ : ∃ a ∈ I, ∀ i ∈ I.erase a, ∀ u, 3 ≤ size L i u := by
    by_cases e : ∃ i ∈ I, ∃ u, size L i u = 2
    · obtain ⟨a,ha,v,hv⟩ := e
      refine ⟨a,ha,?_⟩
      intro i hi u
      have ne : a ≠ i := by intro eq; subst i; exact hd.not_mem_erase hi
      exact h2 a ha i (List.mem_of_mem_erase hi) ne v u hv
    obtain ⟨a,ha⟩ : ∃ a, a ∈ I := by
      cases I with
      | nil => contradiction
      | cons i J => exact ⟨i,List.mem_cons_self⟩
    refine ⟨a,ha,?_⟩
    intro i hi u
    have h := List.mem_of_mem_erase hi
    have := hh i h u
    have ne : size L i u ≠ 2 := fun eq => e ⟨i,h,u,eq⟩
    omega
  have len : (I.erase a).length = 4 := by rw [List.length_erase_of_mem ha,he]
  apply noFourFives hm (hd.erase a) len
  · intro i hi
    apply Classical.byContradiction
    intro no
    apply h344 i (List.mem_of_mem_erase hi)
    intro u
    have := len3 L i
    simp only [sum3,hm] at this
    have := clean i hi 0
    have := clean i hi 1
    have := clean i hi 2
    have ne : size L i u ≠ 5 := fun e => no ⟨u,e⟩
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
  intro i hi j hj ne
  exact hc i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj) ne (clean i hi) (clean j hj)

end Ternary.FiberPair
