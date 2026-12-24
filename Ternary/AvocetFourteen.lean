import Ternary.AvocetClip

/-! At low cost fourteen, either the active columns are thick or each blank axis is charged twice. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem divide (h : Double L) (n : 3*C L 0 + 2*C L 1 ≤ 14) :
    3*axes L ≤ C L 1 ∨ 2*blanks L ≤ C L 2 := by
  by_cases e : ∃ i, Xi L i = 0 ∧ sumI (tax L i) ≤ 1
  · obtain ⟨i,hi,w⟩ := e
    have r := narrow h hi w
    left
    unfold axes; rw [← sum_Xi,← sumI_mul]
    apply sumI_mono; intro j
    have p : lost L j = 0 := by have := sumI_ge (lost L) j; omega
    unfold lost at p
    unfold loud
    split <;> split at p <;> omega
  right
  apply Nat.le_trans _ (tax_total h)
  unfold blanks; rw [← sumI_mul]
  apply sumI_mono; intro i
  by_cases hi : Xi L i = 0
  · have : ¬sumI (tax L i) ≤ 1 := fun w => e ⟨i,hi,w⟩
    simp [quiet,hi]; omega
  simp [quiet,hi]

theorem unit_or_fewer (L : List (Box d)) :
    (∀ j, Xi L j ≤ 1) ∨ axes L < C L 1 := by
  by_cases q : ∀ j, Xi L j ≤ 1
  · exact .inl q
  obtain ⟨i,t⟩ := Classical.not_forall.mp q
  have p := sumI_mono (f := fun j => loud L j + (if j=i then 1 else 0))
    (g := Xi L) (fun j => by
      by_cases e : j=i
      · subst j; unfold loud; split <;> simp <;> omega
      simp only [e,ite_false,loud]; split <;> omega)
  rw [sumI_add,sumI_delta,sum_Xi] at p
  exact .inr p

theorem two_two (h : Double L) (a : C L 0 = 2) (b : C L 1 = 2) :
    6*d ≤ 3*C L 2 + 8 := by
  rcases unit_or_fewer L with q|q
  · have := thin h (by omega) q; omega
  have := Hazel.sparse h (m:=2) (by decide) (by omega)
  have := Myrtle.partition L; omega

theorem two_four (hd : 5 ≤ d) (h : Double L) (a : C L 0 = 2) (b : C L 1 = 4) :
    d ≤ C L 2 + 1 := by
  have := Myrtle.partition L
  have := Hazel.sparse h (m:=1) (by decide) (by omega)
  rcases divide h (by omega) with q|q
  · omega
  rcases unit_or_fewer L with r|r
  · have := thin h (by omega) r; omega
  omega

theorem four_one (h : Double L) (a : C L 0 = 4) (b : C L 1 = 1) :
    2*d ≤ C L 2 + 2 := by
  have := axis_lower L (by omega)
  have := axis_upper L
  have := Myrtle.partition L
  have := divide h (by omega)
  omega

theorem seven (hd : 4 ≤ d) (h : Double L) (a : C L 0 = 0) (b : C L 1 = 7) :
    d ≤ C L 2 + 2 := by
  have := blank_half h a
  have := Myrtle.partition L
  have := Hazel.sparse h (m:=1) (by decide) (by omega)
  have := divide h (by omega)
  omega

end Ternary.Avocet
