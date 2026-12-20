import Ternary.MixedFiberLift
import Ternary.PartnerMixed
import Ternary.PartnerExtra

/-! The full, specifically labelled example cannot be a negative
suffix-budget island in an exact cover, even allowing discarded boxes. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
set_option maxHeartbeats 400000

private theorem unique {x : Window 5} (hx : mask U x = 1) (z : count B x = 0)
    {j k : Fin 5} (ej : allAt j (count B) x = 6) (ek : allAt k (count B) x = 6) :
    j=k := by
  apply Classical.byContradiction; intro ne
  have bound (t : Fin 5) : (if t=j then 1 else 0) + (if t=k then 1 else 0) ≤
      if allAt t (count B) x = 6 then 1 else 0 := by
    by_cases h : t=j
    · subst t; simp [ne,ej]
    by_cases g : t=k
    · subst t; simp [Ne.symm ne,ek]
    simp [h,g]
  have h := sumI_mono bound
  rw [sumI_add,sumI_delta,sumI_delta] at h
  change 1+1 ≤ degreeOf (count B) x at h
  rw [count_eq,fast] at z
  rw [(profile x).2 (by omega),hx] at h
  exact Nat.not_succ_le_self 1 h

private theorem two_dirs {x : Window 5} (p : mask P x = 1) :
    ∃ j k : Fin 5, j ≠ k ∧ allAt j (count B) x = 6 ∧ allAt k (count B) x = 6 := by
  have h := ((profile x).1 p).1
  have m : mask U x = 1 := by
    have := (nesting x).1; have := (nesting x).2
    have : mask U x ≤ 1 := by unfold mask; cases U x <;> decide
    omega
  obtain ⟨j,e⟩ := (exactMask x).mp m
  apply Classical.byContradiction; intro no
  have t (k : Fin 5) : (if allAt k (count B) x=6 then 1 else 0) ≤
      if k=j then 1 else 0 := by
    split
    next a =>
      have z : k=j := Classical.byContradiction (fun ne => no ⟨k,j,ne,a,e⟩)
      simp [z]
    exact Nat.zero_le _
  have u := sumI_mono t
  rw [sumI_delta] at u
  exact Nat.not_le_of_gt h u

private theorem crowd_two {d : Nat} {L : List (Box d)} {x : Window d} {j k : Fin d}
    (ne : j ≠ k) (ej : serves L j x) (ek : serves L k x) : 2 ≤ crowd L x := by
  have t (i : Fin d) : (if i=j then 1 else 0) + (if i=k then 1 else 0) ≤ vote L x i := by
    by_cases h : i=j
    · subst i; simp [ne,vote,ej]
    by_cases g : i=k
    · subst i; simp [Ne.symm ne,vote,ek]
    simp [h,g]
  have e := sumI_mono t
  rw [sumI_add,sumI_delta,sumI_delta] at e
  exact e

variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {a : Window d} {i : Fin d}

theorem noLiftOfData (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5)
    (hU : ∀ x, K (q.lift x) = mask U x)
    (A : ∀ x, mask U x = 1 → count L (q.lift x) = count B x)
    (D : ∀ j x u, 2*(count L (q.lift (put x j u)) - count B (put x j u)) ≤
      allAt j (fun y => count L (q.lift y) - count B y) x) : ¬PartnerLate.Budget L K 11 := by
  let X : Window 5 → Nat := fun x => count L (q.lift x)
  have Z (j x) (e : allAt j X x % 4 = 2) :
      allAt j (fun y => if X y = 0 then 1 else 0) x ≤ 1 := by
    obtain ⟨k,_,m⟩ := lifts q cap j
    unfold X at e
    rw [m.transfer,Corner.line_mod h] at e
    rw [show (fun y => if X y = 0 then 1 else 0) = (fun y => emptyAt L (q.lift y)) from rfl,
      m.transfer]
    exact odd_unique h _ _ (by omega)
  have route (x) (hx : mask U x = 1) (j : Fin 5) (t : allAt j (count B) x = 6) :
      ∃ k, rank L k = rank L i ∧ Matches q k j ∧ serves L k (q.lift x) := by
    obtain ⟨k,r,m⟩ := lifts q cap j
    have e := triangleSix X A x j t
    unfold X at e; rw [m.transfer] at e
    have c := Corner.line_mod h (q.lift x) k
    have ok : field L k (q.lift x) % 2 = 1 := by omega
    refine ⟨k,r,m,⟨ok,fun t g => r.symm ▸ rank_first S _ ((hU x).trans hx) t g⟩,?_⟩
    have z : ∃ u, count B (put x j u) = 0 := by
      apply Classical.byContradiction; intro no
      have w (u) : count B (put x j u) = 2 :=
        (zero_or_two _).resolve_left (fun p => no ⟨u,p⟩)
      simp only [allAt,sum4,sum3,w] at t
      exact (by decide : (8:Nat) ≠ 6) t
    obtain ⟨u,z⟩ := z
    refine ⟨u,?_⟩
    rw [←m _ _]
    exact (A _ (((wholeLine x j).mpr t).1 u)).trans z
  refine noBudget h q.lift ?_ A ?_ ?_
  · intro f
    have eq := q.integral (fun x => K x*f x)
      (fun x g => S.fixed x (fun e => by simp [e] at g))
    simp only [hU] at eq
    exact eq.symm
  · intro x eo
    obtain ⟨u,z⟩ := ordinary_selected x eo
    obtain ⟨j,t,n⟩ : ∃ j, allAt j (count B) x = 6 ∧ axis x j ≠ none := by
      unfold ordinary at eo; split at eo
      next b => exact b.2
      exact False.elim ((by decide : (0:Nat) ≠ 1) eo)
    obtain ⟨k,r,m,s⟩ := route x u j t
    refine ⟨k,s.1,?_,by rw [m.axisEq]; exact n⟩
    change sumI (fun y => if rank L y = rank L k then field L y (q.lift x) % 2 else 0) = 1
    rw [←sumI_delta k]
    apply congrArg sumI
    funext y
    by_cases g : y=k
    · subst y; simp [s.1.1]
    rw [ite_eq_right g]
    split
    next eq =>
      apply Classical.byContradiction; intro nz
      obtain ⟨v,mv⟩ := q.move y ((component_iff y).mpr (eq.trans r))
      have r' : Matches q y v := mv
      have odd : allAt v X x % 4 = 2 := by
        unfold X; rw [r'.transfer,Corner.line_mod h]; omega
      have same := unique u z ((exactField X A D Z x u z v).mp odd) t
      subst v
      exact g (r'.uniq m)
    rfl
  · intro x hp
    have hx : mask U x = 1 := by
      have := (nesting x).1; have := (nesting x).2
      have : mask U x ≤ 1 := by unfold mask; cases U x <;> decide
      omega
    obtain ⟨j,k,ne,ej,ek⟩ := two_dirs hp
    obtain ⟨t,_,mt,st⟩ := route x hx j ej
    obtain ⟨v,_,mv,sv⟩ := route x hx k ek
    exact crowd_two (fun eq => by subst v; exact ne (mt.uniqueAxis mv)) st sv

theorem noLift (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5)
    (hB : count (q.project K L) = count B)
    (hU : ∀ x, K (q.lift x) = mask U x) : ¬PartnerLate.Budget L K 11 := by
  let X : Window 5 → Nat := fun x => count L (q.lift x)
  have A (x) (hx : mask U x = 1) : X x = count B x := by
    rw [←hB]; exact (q.mass S.fixed L x ((hU x).trans hx)).symm
  have D (j x u) : 2*(X (put x j u) - count B (put x j u)) ≤
      allAt j (fun y => X y - count B y) x := by
    rw [←hB]; exact extraD q S.fixed L j x u
  exact noLiftOfData h S cap q hU A D

end Ternary.Active.Refine.Foot.Mixed
