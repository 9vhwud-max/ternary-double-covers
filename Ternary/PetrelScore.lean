import Ternary.PetrelSeven

/-! A seven-line point-free cover with at most five pairs has no weak child. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem Small.no_weak (H : Small A) (i : Fin 6) (v : Z) :
    weak (restrictList A i v)≠1 := by
  intro w
  have q := w
  unfold weak at q
  split at q
  · next g =>
    have u := one_cut A i v
    have a := H.a; have b := H.b
    have p : 0<Xi A i := by omega
    have t (j) : 3*Y A i j v + 12*(if j=i then 1 else 0) ≤ 4*Xi A j := by
      by_cases e : i=j
      · subst j; rw [y_self,ite_eq_left rfl]; have := H.thick _ p; omega
      rw [ite_eq_right (Ne.symm e)]
      have x := Y_cap A i j e v
      by_cases z : Xi A j=0
      · have := H.blank_edge p z
        obtain ⟨l,hl⟩ := two_cut A i j e v
        have := weak_column (restrict_double H.double i v) w l
        omega
      have y : 0<Xi A j := by omega
      have := H.full_edge p y e
      have := H.thick j y
      omega
    have r := sumI_mono t
    rw [sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sum_Xi,sumY] at r
    omega
  · contradiction

theorem normal (h : Double B) (w : weak B≠1) :
    58≤9*C B 0+2*premium B := by
  have u : weak B=0 := by
    unfold weak at w ⊢; split at w
    · exact (w rfl).elim
    · next t => rw [ite_eq_right t]
  by_cases a : C B 0≤5
  · have := child_price h a; omega
  by_cases x : C B 0=6 ∧ C B 1=0 ∧ C B 2=0
  · have p := points_gap (by decide) h x.1 x.2.1 x.2.2
    have t := Skylark.weight_scale h; unfold Skylark.low at t
    have := gap_eq h
    unfold premium; omega
  unfold premium; omega

theorem Small.score (H : Small A) : 459≤sumCuts premium A := by
  have t : sumCuts (fun _ => 58) A ≤
      sumCuts (fun B => 9*C B 0+2*premium B) A := by
    unfold sumCuts; apply sumI_mono; intro i
    have p (v) := normal (restrict_double H.double i v) (H.no_weak i v)
    have := p 0; have := p 1; have := p 2
    simp only [sum3]; omega
  have e : sumCuts (fun B => C B 0) A=6*C A 0+2*C A 1 := all_axes A 0
  rw [const_sum,cut_add,cut_mul,cut_mul,e,H.a,H.b] at t
  omega

end Ternary.Petrel
