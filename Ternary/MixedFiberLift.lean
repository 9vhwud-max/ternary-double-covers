import Ternary.MixedFiberBudget

/-! Transport of all five local directions along a full-size section. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {a : Window d} {i : Fin d}
variable {q : Section (component L i) a 5}

def Matches (q : Section (component L i) a 5) (k : Fin d) (j : Fin 5) : Prop :=
  ∀ x u, q.lift (put x j u) = put (q.lift x) k u

theorem Matches.axisEq {j : Fin 5} {k : Fin d} (m : Matches q k j) (x : Window 5) :
    axis (q.lift x) k = axis x j := by
  have t := m x (axis x j)
  rw [put_back] at t
  exact (congrArg (fun c : Window d => axis c k) t).trans (axis_put_self ..)

theorem Matches.uniq {j : Fin 5} {k t : Fin d} (m : Matches q k j) (r : Matches q t j) :
    k = t := by
  apply Classical.byContradiction; intro ne
  let x : Window 5 := (none,none,none,none,none,())
  have e (u : Cut) : u = axis (q.lift x) t := by
    rw [←axis_put_other _ _ _ u ne,←m x u,r x u,axis_put_self]
  exact (show none ≠ some (0 : Fin 3) by decide) ((e none).trans (e _).symm)

theorem Matches.uniqueAxis {j t : Fin 5} {k : Fin d} (m : Matches q k j) (r : Matches q k t) :
    j = t := by
  apply Classical.byContradiction; intro ne
  let x : Window 5 := (none,none,none,none,none,())
  have e (u : Cut) : u = axis x t := by
    rw [←axis_put_other _ _ _ u ne,←r.axisEq,m.axisEq,axis_put_self]
  exact (show none ≠ some (0 : Fin 3) by decide) ((e none).trans (e _).symm)

private theorem rank_le {k : Fin d} (e : Path L i k) : rank L i ≤ rank L k := by
  induction e with
  | nil => exact Nat.le_refl _
  | step _ h ih => exact Nat.le_trans ih (ordered _ _ h)

theorem component_iff (k : Fin d) : component L i k ≠ 0 ↔ rank L k = rank L i := by
  constructor
  · intro e
    have h : Path L i k ∧ Path L k i := by
      unfold component at e; split at e <;> first | assumption | contradiction
    exact Nat.le_antisymm (rank_le h.2) (rank_le h.1)
  · intro e
    have : component L i k = 1 := ite_eq_left (same_component e.symm)
    omega

theorem lifts (q : Section (component L i) a 5) (cap : sumI (component L i) = 5)
    (j : Fin 5) : ∃ k, rank L k = rank L i ∧ Matches q k j := by
  classical
  apply Classical.byContradiction; intro no
  let bin (r : Fin 5) (k : Fin d) : Nat :=
    if rank L k = rank L i ∧ Matches q k r then 1 else 0
  have bound (r : Fin 5) : sumI (bin r) ≤ 1 := by
    by_cases ex : ∃ k, Matches q k r
    · obtain ⟨k,h⟩ := ex
      rw [←sumI_delta k]
      apply sumI_mono; intro t
      unfold bin; split
      next e => rw [ite_eq_left (e.2.uniq h)]; decide
      exact Nat.zero_le _
    have eq : bin r = fun _ => 0 := by
      funext t
      exact ite_eq_right (fun h => ex ⟨t,h.2⟩)
    rw [eq,sumI_zero]; decide
  have zero : sumI (bin j) = 0 := by
    have eq : bin j = fun _ => 0 := by
      funext t; exact ite_eq_right (fun h => no ⟨t,h⟩)
    rw [eq,sumI_zero]
  have cover (k : Fin d) :
      component L i k ≤ bin 0 k + bin 1 k + bin 2 k + bin 3 k + bin 4 k := by
    by_cases e : component L i k = 0
    · omega
    obtain ⟨t,h⟩ := q.move k e
    have b : bin t k = 1 := ite_eq_left ⟨(component_iff k).mp e,h⟩
    have : component L i k ≤ 1 := by unfold component; split <;> decide
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  have h := sumI_mono cover
  simp only [cap,sumI_add] at h
  have := bound 0; have := bound 1; have := bound 2; have := bound 3; have := bound 4
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

theorem Matches.transfer {k : Fin d} {j : Fin 5} (m : Matches q k j)
    (f : Window d → Nat) (x : Window 5) :
    allAt j (fun y => f (q.lift y)) x = allAt k f (q.lift x) := by
  simp only [allAt,sum4,sum3,m _ _]

theorem rank_first (S : Island L K a i) (x : Window d) (hx : K x = 1)
    (k : Fin d) (hk : field L k x % 2 = 1) : rank L i ≤ rank L k := by
  have w := S.connected x (by omega)
  have ex : ∃ t, serves L t x := by
    cases w with
    | here => exact ⟨i,S.direction⟩
    | step _ e u => exact ⟨_,keep e u⟩
  obtain ⟨t,g⟩ := ex
  rw [←(fixed_outside S.direction w).2 t g]
  exact g.1.2 k hk

end Ternary.Active.Refine.Foot.Mixed
