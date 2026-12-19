import Ternary.SevenStar

/-! A four-plus-three split cannot concentrate all neighbours of the
four-weight direction on two prescribed axes. -/
namespace Ternary.Joint
open Lower Chart

theorem seven_spread {L : List (Box 8)} (h : Double L) (ha : C L 0=0)
    (hb : C L 1=7) (hc : C L 2=7) {j s : Fin 8} (hne : j ≠ s)
    (hj : Xi L j=4) (hs : Xi L s=3) (a b : Fin 8) :
    ∃ k, k ≠ a ∧ k ≠ b ∧ Xij L j k ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  have ht := sumI_mono (fun k => show 2 ≤ sumI (fee L k) +
      2*(if k=j then 1 else 0) + 2*(if k=s then 1 else 0) +
      2*(if k=a then 1 else 0) + 2*(if k=b then 1 else 0) by
    by_cases kj : k=j
    · rw [ite_eq_left kj]; omega
    by_cases ks : k=s
    · rw [ite_eq_left ks]; omega
    by_cases ka : k=a
    · rw [ite_eq_left ka]; omega
    by_cases kb : k=b
    · rw [ite_eq_left kb]; omega
    have hz : Xij L j k = 0 := Classical.byContradiction (fun he => bad ⟨k,ka,kb,he⟩)
    have := star_pay h ha hb hne hj hs k kj ks
    omega)
  rw [show sumI (fun _ : Fin 8 => 2) = 16 by rfl] at ht
  simp only [sumI_add,sumI_mul,sumI_delta] at ht
  have := fee_total h ha
  omega

end Ternary.Joint
