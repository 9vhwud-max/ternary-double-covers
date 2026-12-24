import Ternary.IbisCubic

/-! A unit column must also pay for its own section with no point boxes. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem two_terms (f : Fin d → Nat) (ij : i ≠ j) : f i + f j ≤ sumI f := by
  have p := sumI_mono (f := fun k => f i*(if k=i then 1 else 0) +
      f j*(if k=j then 1 else 0)) (g := f) (fun k => by
    by_cases e : k=i
    · subst k; simp [ij]
    by_cases t : k=j
    · subst k; simp [ij.symm]
    simp [e,t])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using p

theorem point_free (h : Double L) (a : C L 0 ≤ 2) (hi : Xi L i ≤ 1) :
    ∃ v, sources L i v = 0 := by
  have t := source_sum L i
  unfold sum3 at t
  have := (child_cost h i 0).2.1
  have := (child_cost h i 1).2.1
  by_cases e : sources L i 0 = 0
  · exact ⟨0,e⟩
  by_cases e : sources L i 1 = 0
  · exact ⟨1,e⟩
  exact ⟨2,by omega⟩

theorem shout_at (h : Double L) (z : sources L i v = 0) :
    ∃ j, i ≠ j ∧ 3 ≤ Y L i j v := by
  obtain ⟨j,hj⟩ := find_odd (fun j => Y L i j v) (zero_odd h z)
  have := (child_cost h i v).2.2 z j
  exact ⟨j,fun e => by subst j; rw [y_self] at hj; contradiction,by omega⟩

noncomputable def dues (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if Xi L i = 0 then
    if Xi L j = 0 then (if shout L i j then 6 else 0) else 2*Xij L i j
  else Xij L i j

theorem dues_pair (h : Double L) (i j : Fin d) :
    dues L i j + dues L j i ≤ 3*Xij L i j := by
  classical
  by_cases hi : Xi L i = 0
  · by_cases hj : Xi L j = 0
    · have := tax_pair h i j
      simp only [tax,dues,hi,hj,ite_true] at *
      by_cases u : shout L i j <;> by_cases v : shout L j i <;> simp [u,v] at this ⊢ <;> omega
    · simp [dues,hi,hj,Xij_symm L j i]; omega
  by_cases hj : Xi L j = 0 <;> simp [dues,hi,hj,Xij_symm L j i] <;> omega

theorem dues_sum (h : Double L) :
    sumI (fun i => sumI (dues L i)) ≤ 3*C L 2 := by
  have ht := sumI_mono (fun i => sumI_mono (dues_pair h i))
  simp only [sumI_add,sumI_mul,← Sora.transpose (dues L),sum_Xij] at ht
  omega

end Ternary.Avocet
