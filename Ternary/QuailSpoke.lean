import Ternary.QuailLetters

/-! A tight centre cannot accommodate the demands of every other axis. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

variable {u i' j' : Fin (n+1)} {g : Fin (n+1) → Z}

theorem spokes (e : ∀ i, i ≠ u → 3 ≤ Xij A i u) :
    6*n ≤ sum3 (fun w => C (restrictList A u w) 1) := by
  have q : sumI (fun _ : Fin (n+1) => 6*1) ≤
      sumI (fun j => sum3 (Y A u j) + 6*(if j=u then 1 else 0)) := by
    apply sumI_mono; intro j
    by_cases t : j = u
    · simp [t]
    simp only [t,ite_false]
    rw [Y_sum A u j (Ne.symm t),Xij_symm A u]
    have := e j t; omega
  rw [sumI_mul,Myrtle.sumOne,sumI_add,sumI_mul,sumI_delta] at q
  simp only [sum3,sumI_add,sumY] at q ⊢
  omega

theorem clean_star (hd : 6 ≤ n) (H : Hub A u g) (z : 13 ≤ C A 2)
    (e : ∀ i, i ≠ u → clean A i) :
    6*n ≤ sum3 (fun w => C (restrictList A u w) 1) := by
  apply spokes; intro i a
  obtain ⟨j,ij,p,t⟩ := target H.double H.noPoints H.center H.rest i a
  by_cases b : j = u
  · subst j; exact p
  · exact (clean_closed hd H ij a b (e j b) z (t b)).elim

theorem no_equality (hd : 6 ≤ n) (ev : n%2=0) (H : Hub A u g) (z : 13 ≤ C A 2)
    (e : sumCuts minimum A = sumCuts fee A) : False := by
  have r : ∀ j, clean A j := by
    intro j w
    exact (Ibis.all_tight (F:=minimum) (G:=fee) (basic hd ev H) e j w).symm
  have t := clean_star hd H z (fun i _ => r i)
  have p (w : Z) : C (restrictList A u w) 1 ≤ 6 := by
    have q := r u w
    rw [minimum,center_two H] at q
    exact (paid_fee hd ev (restrict_double H.double u w) (center_two H w)).2 q
  have := p 0; have := p 1; have := p 2
  simp only [sum3] at t
  omega

end Ternary.Quail
