import Ternary.AdaptBlock

/-! A violation must survive every simultaneous choice of omitted axes. -/
namespace Ternary.Active.Refine.Cascade.Adapt
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)}

/-- A witness linked to a single cut and a single issuing hole. -/
def Fork (L : List (Box d)) (i : Fin d) :=
  ∃ A x j k, Cut41 L A ∧ stuck L A x ≠ 0 ∧ ¬ A i ∧ A j ∧ A k ∧ j ≠ k ∧
    ticket L A i x = 1 ∧ Contact L A x i j ∧ Contact L A x i k

theorem bad_choice (cov : Double L) (sm : L.length < 2^d)
    {A : Fin d → Prop} (c : Cut41 L A) : ∃ i, ¬A i ∧ Fork L i := by
  apply Classical.byContradiction
  intro h
  have t (y) : stuck L A y = 0 := by
    apply Classical.byContradiction; intro b
    obtain ⟨i,j,k,n,a,s,v,p,q,r⟩ := two_targets cov b
    exact h ⟨i,n,A,y,j,k,c,b,n,a,s,v,p,q,r⟩
  apply Nat.not_le_of_lt sm
  apply enough cov c
  rw [funext t,census_const,Nat.zero_mul,Nat.mul_zero]; exact Nat.zero_le _

theorem all_five (cov : Double L) (five : Five L) (sm : L.length < 2^d) :
    ∃ i, sumI (component L i) = 5 ∧ ∀ j, rank L j = rank L i → Fork L j := by
  apply Classical.byContradiction
  intro no
  let Q r j := rank L j = r ∧ (sumI (component L j) = 5 → ¬ Fork L j)
  have possible (i : Fin d) : ∃ j, Q (rank L i) j := by
    by_cases a : sumI (component L i) = 5
    · have e : ∃ j, rank L j = rank L i ∧ ¬ Fork L j := by
        apply Classical.byContradiction
        intro h
        exact no ⟨i,a,fun j s => Classical.byContradiction (fun b => h ⟨j,s,b⟩)⟩
      obtain ⟨j,t,h⟩ := e
      exact ⟨j,t,fun _ => h⟩
    exact ⟨i,rfl,fun b => (a b).elim⟩
  let g (i) := Classical.choose (possible i)
  have prop (i) : Q (rank L i) (g i) := Classical.choose_spec (possible i)
  have same (i j) (a : rank L i = rank L j) : g i = g j := by
    have h (r s : Nat) (p : ∃ k, Q r k) (q : ∃ k, Q s k)
        (b : r=s) : Classical.choose p = Classical.choose q := by subst s; rfl
    exact h _ _ _ _ a
  have c := trim five (omitAt:=g) (fun i => (prop i).1) same
  obtain ⟨i,p,h⟩ := bad_choice cov sm c
  have e : i = g i := Classical.byContradiction (fun n => p (.inr n))
  have y := (prop i).2
  rw [← e] at y
  have z : ¬ sumI (component L i) ≤ 4 := fun t => p (.inl t)
  have := five i
  exact y (by omega) h

theorem fork_row (cov : Double L) {i : Fin d} (f : Fork L i) :
    ∃ A x j k, count L x = 0 ∧ field L i x % 2 = 1 ∧
      (∀ m, field L m x % 2 = 1 → m = i ∨ rank L i < rank L m) ∧
      j ≠ k ∧ Contact L A x i j ∧ Contact L A x i k ∧
      (∀ u, 0 < count L (put x i u) → count L (put x i u) = 2 ∧
        ∃ l, Live L A l (put x i u) ∧ changes L i l) := by
  obtain ⟨A,x,j,k,c,b,_,_,_,jk,ti,cj,ck⟩ := f
  obtain ⟨a,z,r,p,tr,h⟩ := blocked cov b
  have ri : r = i := by
    apply Classical.byContradiction; intro ne
    have q (m : Fin d) :
        (if m=r then 1 else 0) + (if m=i then 1 else 0) ≤
          allAt m (ticket L A m) x := by
      have s := all_ge m (ticket L A m) x (axis x m)
      rw [put_back] at s
      by_cases e : m=r
      · subst m; simpa [tr,ne] using s
      by_cases u : m=i
      · subst m; simpa [ti,e] using s
      simp [e,u]
    have s := sumI_mono q
    rw [sumI_add,sumI_delta,sumI_delta] at s
    have := Nat.le_trans s (congestion cov c.2 x)
    omega
  subst r
  refine ⟨A,x,j,k,z,p.2.1,?_,jk,cj,ck,h⟩
  intro m o
  have n : ¬ A m := fun t => Y_eq.mp a ⟨m,t,o⟩
  rcases Nat.eq_or_lt_of_le (p.2.2 m n o) with e|e
  · left; apply Classical.byContradiction
    intro ne
    have q (s) : (if s=m then 1 else 0) + (if s=i then 1 else 0) ≤
        band L (fun j => ¬ A j) i s := by
      by_cases t : s=m
      · subst s; simp [band,n,component,same_component e,ne]
      by_cases t' : s=i
      · subst s; simp [band,p.1,component,Path.nil,t]
      simp [t,t']
    have s := sumI_mono q
    rw [sumI_add,sumI_delta,sumI_delta] at s
    have := c.2 i p.1
    omega
  exact .inr e

end Ternary.Active.Refine.Cascade.Adapt
