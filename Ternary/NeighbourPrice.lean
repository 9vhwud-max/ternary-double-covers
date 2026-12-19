import Ternary.Companion
import Ternary.SmallChild
import Ternary.NeighbourCount

/-! A quantitative joint cut from the number of different neighbours. -/
namespace Ternary.Joint
open Lower Chart

private theorem cost3 (L : List (Box 9)) (i : Fin 9) :
    sum3 (fun v => C (restrictList L i v) 2) + sumI (Xij L i) = C L 2 + 2*deg3 L i := by
  rw [per_axis,deg2]
  simp only [C,deg3,← total_scale,← total_plus]
  apply congrArg (total L); funext x
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> grind

private theorem other_two (v : Fin 3) : ∃ p q : Fin 3, p ≠ v ∧ q ≠ v ∧ p ≠ q ∧
    ∀ r, (Side.omitOne r).hit v ≤ (Side.omitOne r).hit p + (Side.omitOne r).hit q := by
  revert v; decide +kernel

private theorem perm_sum (v p q : Fin 3) (hp : p ≠ v) (hq : q ≠ v) (hne : p ≠ q)
    (f : Fin 3 → Nat) : f v + f p + f q = sum3 f := by
  have he (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rw [sum3]
  rcases he v with rfl|rfl|rfl <;> rcases he p with rfl|rfl|rfl <;>
    rcases he q with rfl|rfl|rfl <;> omega

theorem neighbour_price {L : List (Box 9)} {s i : Fin 9} {v : Fin 3}
    (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3) (hs : Xi L s = 3)
    (hi : Xi L i = 0) (hne : i ≠ s) (his : Xij L i s = 0)
    (ht : sumI (Xij L i) = 5)
    (hm : ∀ j, Xij L i j = 5 → sumI (Xij L j) = 5)
    (hv : C (restrictList L i v) 1 = 7)
    (hc : C L 2 = 20) : 13 ≤ deg3 L i := by
  obtain ⟨j,hjs,hji,hx,hy,hy'⟩ := model_pairs h ha hb hs hi hne his ht hv
  obtain ⟨j',hj'⟩ := keep i j (Ne.symm hji)
  obtain ⟨s',hs'⟩ := keep i s hne
  rw [keep_Y L i j (Ne.symm hji) v j' hj'] at hy
  rw [keep_Y L i s hne v s' hs'] at hy'
  have ne : j' ≠ s' := by intro e; subst j'; omega
  have he (w : Fin 3) : C (restrictList L i w) 0 = 0 := by have := one_cut L i w; omega
  have thin (w : Fin 3) (hw : w ≠ v) :
      14 + neighbours (restrictList L i w) j' ≤ C (restrictList L i w) 2 := by
    have ⟨hr,hj⟩ := other_child h ha hb hs hi hne his ht hv hw hx
    rw [keep_Y L i j (Ne.symm hji) w j' hj'] at hj
    exact small_count (restrict_double h i w) (he w) hr hj
  obtain ⟨p,q,hp,hq,hpq,hle⟩ := other_two v
  have hl := large_count (restrict_double h i v) (he v) hv ne hy hy'
  have hfull : sumI (Xij L j) = Xij L j i := by rw [hm j hx,Xij_symm,hx]
  let nz (w : Fin 3) (k : Fin 8) := if Xij (restrictList L i w) j' k = 0 then 0 else 1
  have H := sumI_mono (fun k => show nz v k ≤ nz p k + nz q k by
    by_cases hn : j' = k
    · subst k; simp [nz,Xij]
    have := companion_cap hji hn hj' hfull hle
    unfold nz; split <;> split <;> split <;> omega)
  rw [sumI_add] at H
  change neighbours (restrictList L i v) j' ≤
    neighbours (restrictList L i p) j' + neighbours (restrictList L i q) j' at H
  have H₁ := thin p hp
  have H₂ := thin q hq
  have H₃ := cost3 L i
  rw [← perm_sum v p q hp hq hpq] at H₃
  omega

end Ternary.Joint
