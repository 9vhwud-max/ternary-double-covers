import Ternary.MixedFiber

/-! Adding a leading axis without changing any tail field modulo two
cannot produce a strongly connected component on all six axes. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart

theorem rankFive {L : List (Box 6)}
    (const : ∀ (j : Fin 5) (x : Window 5) (u v : Cut),
      field L j.succ (u,x) % 2 = field L j.succ (v,x) % 2) : Five L := by
  have stays {i j : Fin 6} (p : Path L i j) : i = 0 → j = 0 := by
    induction p with
    | nil => exact id
    | @step j k _ edge ih =>
      intro hi
      have ej := ih hi
      subst j
      cases k using Fin.cases with
      | zero => rfl
      | succ t =>
        obtain ⟨⟨v,x⟩,u,_,ne⟩ := edge
        exact False.elim (ne (const t x u v))
  intro i
  by_cases h : i = 0
  · subst i
    have ub (j : Fin 6) : component L 0 j ≤ if j = 0 then 1 else 0 := by
      unfold component
      split
      next h => rw [ite_eq_left (stays h.1 rfl)]; decide
      exact Nat.zero_le _
    have e := sumI_mono ub
    rw [sumI_delta] at e
    exact Nat.le_trans e (by decide)
  have z : component L i 0 = 0 := ite_eq_right (fun p => h (stays p.2 rfl))
  rw [sumI,z,Nat.zero_add]
  have ub (j : Fin 5) : component L i j.succ ≤ 1 := by
    unfold component; split <;> decide
  exact sumI_mono (g := fun _ : Fin 5 => 1) ub

end Ternary.Active.Refine.Foot.Mixed
