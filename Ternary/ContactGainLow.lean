import Ternary.ContactGainRows
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem low (w : Five L) (s : Island L K a i)
    (small : subtotal K (spare L) < 20) :
    19*T L K ≤ 4860 + 12*census 1 1 (F L K) := by
  have row (j) : (10*T L K)*component L i j ≤ 1944 * component L i j +
      4*census 1 1 (edge L K j) + census 1 1 (Q L K i j) := by
    by_cases u : component L i j = 1
    · have t := census_mono 1 1 (low_row w s small j u)
      simp only [census_add,census_mul,average,(tally (K:=K) w).2] at t
      have := vol a w i; rw [u,Nat.mul_one]; omega
    have v : component L i j = 0 := by unfold component at u ⊢; split <;> grind
    simp [v]
  by_cases e : ∃ x, V L K x ≠ 0
  · obtain ⟨x,b⟩ := e
    obtain ⟨j,m⟩ : ∃ j, edge L K j x ≠ 0 := by
      apply Classical.byContradiction; intro h
      have z (j) : edge L K j x = 0 := Classical.byContradiction (fun e => h ⟨_,e⟩)
      simp [V,z,sumI_zero] at b
    have eq := Nat.le_antisymm (w i) (relation s m).2.2
    have z := sumI_mono row
    rw [sumI_mul,sumI_add,sumI_add,sumI_mul,sumI_mul,eq,←census_sumI 1 1 (edge L K),
      ←census_sumI 1 1 (Q L K i)] at z
    have p := census_mono 1 1 (qsum w s)
    rw [census_mul] at p
    change _ ≤ _ + 4*census 1 1 (V L K) + _ at z
    rw [(tally (K:=K) w).1] at z; omega
  have z (x) : V L K x = 0 := Classical.byContradiction (fun h => e ⟨_,h⟩)
  have t := (tally (K:=K) w).1
  rw [funext z,census_const,Nat.zero_mul] at t; omega

theorem charge (h : Double L) (w : Five L) (s : Island L K a i) :
    subtotal K (emptyAt L) ≤ 27*subtotal K (spare L) := by
  by_cases z : subtotal K (spare L) < 20
  · have := low w s z
    have := defect h w s
    have := local_min h w s; omega
  have := broad h w s; omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
