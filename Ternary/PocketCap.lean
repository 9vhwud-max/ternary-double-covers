import Ternary.Island

/-! Ternary volume of a family of parallel lines after collapsing
the two allowed positions of each line to a single representative. -/
namespace Ternary.Active.Refine.Foot.Offset.Toll
open Chart Lower

private theorem ternary_mask {d : Nat} (g : Fin d → Nat) (s : Fin d → Cut)
    (K : Window d → Nat) (cap : ∀ x, K x ≤ 2)
    (loc : ∀ x, K x ≠ 0 → ∀ k, if g k = 0 then axis x k = s k else axis x k ≠ none) :
    census 1 1 K ≤ 3 ^ sumI g * 2 := by
  induction d with
  | zero => exact cap ()
  | succ n ih =>
    let P (x : Window n) := max (max (K (none,x)) (K (some 0,x)))
      (max (K (some 1,x)) (K (some 2,x)))
    have small (x : Window n) : P x ≤ 2 := by
      have := cap (none,x); have := cap (some 0,x)
      have := cap (some 1,x); have := cap (some 2,x)
      unfold P; omega
    have sub (x : Window n) (p : P x ≠ 0) (k : Fin n) :
        if g k.succ = 0 then axis x k = s k.succ else axis x k ≠ none := by
      obtain ⟨u,b⟩ : ∃ u : Cut, K (u,x) ≠ 0 := by
        apply Classical.byContradiction
        intro a
        have z (u : Cut) : K (u,x) = 0 := Classical.byContradiction fun q => a ⟨u,q⟩
        simp [P,z] at p
      exact loc (u,x) b k.succ
    have t := ih (fun k => g k.succ) (fun k => s k.succ) P small sub
    rw [sumI,Nat.pow_add,Nat.mul_assoc,census]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ t)
    rw [←census_mul]
    apply census_mono
    intro x
    by_cases h : g 0 = 0
    · have fixed (u : Cut) : u ≠ s 0 → K (u,x) = 0 := by
        intro n
        apply Classical.byContradiction
        intro b
        have a := loc (u,x) b 0
        rw [ite_eq_left h] at a
        exact n a
      have h0 := fixed none; have h1 := fixed (some 0)
      have h2 := fixed (some 1); have h3 := fixed (some 2)
      rw [h,Nat.pow_zero,Nat.one_mul]
      unfold P
      cases hs : s 0 with
      | none => simp [hs] at h1 h2 h3; omega
      | some v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with e|e|e <;> subst v <;>
          simp [hs] at h0 h1 h2 h3 <;> omega
    have z : K (none,x) = 0 := by
      apply Classical.byContradiction
      intro b
      have a := loc (none,x) b 0
      rw [ite_eq_right h] at a
      exact a rfl
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 3 ≤ 3^(g 0) from
      Nat.pow_le_pow_right (show 0<3 by decide) (show 1 ≤ g 0 by omega)))
    unfold P; omega

theorem pencil {d : Nat} {i j : Fin d} (ij : i ≠ j) (f : Fin d → Nat)
    (fi : f i = 1) (fj : f j = 1) (sz : sumI f ≤ 5) (a : Window d)
    (M : Window d → Nat) (fix : ∀ x, M x ≠ 0 → ∀ k, f k = 0 → axis x k = axis a k)
    (star : ∀ x, M x ≠ 0 → axis x i = none)
    (letters : ∀ x, M x ≠ 0 → ∀ k, f k ≠ 0 → i ≠ k → axis x k ≠ none)
    (cap : ∀ x, allAt j M x ≤ 2) : census 1 1 M ≤ 54 := by
  let K (x : Window d) := if axis x j = none then allAt j M x else 0
  have eq (x) : allAt j K x = allAt j M x := by
    simp only [allAt,sum4,sum3,K,axis_put_self,put_twice,ite_true,reduceCtorEq,
      ite_false,Nat.add_zero]
  have aeq := congrArg (census 1 1) (funext eq)
  rw [average,average] at aeq
  let g (k : Fin d) := if k=i ∨ k=j then 0 else f k
  let s (k : Fin d) := if k=i ∨ k=j then none else axis a k
  have cost : sumI g ≤ 3 := by
    have row (k) : g k + (if k=i then 1 else 0) + (if k=j then 1 else 0) = f k := by
      by_cases h : k=i
      · subst k; simp [g,fi,ij]
      by_cases b : k=j
      · subst k; simp [g,fj,Ne.symm ij]
      simp [g,h,b]
    have e := congrArg sumI (funext row)
    rw [sumI_add,sumI_add,sumI_delta,sumI_delta] at e
    omega
  have small (x) : K x ≤ 2 := by unfold K; split; exact cap x; decide
  have loc (x) (p : K x ≠ 0) (k) :
      if g k = 0 then axis x k = s k else axis x k ≠ none := by
    have xj : axis x j = none := by
      unfold K at p
      split at p
      · assumption
      contradiction
    obtain ⟨u,b⟩ : ∃ u, M (put x j u) ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have z (u) : M (put x j u) = 0 := Classical.byContradiction fun q => no ⟨u,q⟩
      simp [K,allAt,sum4,sum3,z] at p
    by_cases e : k=j
    · subst k; simp [g,s,xj]
    have q := axis_put_other x j k u (Ne.symm e)
    by_cases t : k=i
    · subst k
      have xi := q.symm.trans (star _ b)
      simp [g,s,xi]
    simp only [g,s,t,e,or_self,ite_false]
    rw [←q]
    split
    · exact fix _ b k (by assumption)
    exact letters _ b k (by assumption) (Ne.symm t)
  have t := ternary_mask g s K small loc
  have m : 3 ^ sumI g ≤ 27 :=
    Nat.pow_le_pow_right (show 0 < 3 by decide) cost
  omega

end Ternary.Active.Refine.Foot.Offset.Toll
