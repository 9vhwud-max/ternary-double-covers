import Ternary.ForkCountMin

/-! Count a ticket hole only once over all choices of deletion. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x : Window d} {i j : Fin d}

theorem first (v : Witness L i x) :
    count L x = 0 ∧ Live L (fun _ => True) i x ∧
      ∀ j, field L j x % 2 = 1 → j=i ∨ rank L i < rank L j := by
  obtain ⟨A,c,_,ti⟩ := v
  have z : count L x = 0 := by
    by_cases a : count L x = 0
    · exact a
    simp [ticket,owner,emptyAt,a] at ti
  have p : Live L (fun k => ¬ A k) i x := by
    apply Classical.byContradiction; intro h
    simp [ticket,owner,bit,h] at ti
  have y : Y L A x = 1 := by simpa [ticket,owner,bit,emptyAt,z,p] using ti
  have off (m) (o : field L m x % 2 = 1) : ¬ A m := fun a => Y_eq.mp y ⟨m,a,o⟩
  refine ⟨z,⟨⟨trivial,p.1.2.1,fun m _ o => p.1.2.2 m (off m o) o⟩,p.2⟩,?_⟩
  intro m o
  have n := off m o
  rcases Nat.eq_or_lt_of_le (p.1.2.2 m n o) with e|e
  · left; apply Classical.byContradiction
    intro ne
    have q (s) : (if s=m then 1 else 0) + (if s=i then 1 else 0) ≤
        band L (fun j => ¬ A j) i s := by
      by_cases t : s=m
      · subst s; simp [band,n,component,same_component e,ne]
      by_cases t' : s=i
      · subst s; simp [band,p.1.1,component,Path.nil,t]
      simp [t,t']
    have s := sumI_mono q
    rw [sumI_add,sumI_delta,sumI_delta] at s
    have := c.2 i p.1.1
    omega
  exact .inr e

theorem unique_first (v : Witness L i x) (p : Live L (fun _ => True) j x) : j=i := by
  have u := first v
  have e := p.1.2.2 i trivial u.2.1.1.2.1
  exact (u.2.2 j p.1.2.1).resolve_right (Nat.not_lt_of_le e)

theorem crossing (cov : Double L) (v : Witness L i x) :
    ∃ A, Cut41 L A ∧
      (∃ j k, j ≠ k ∧ Contact L A x i j ∧ Contact L A x i k) ∧
      ∀ u, 0 < count L (put x i u) → count L (put x i u) = 2 ∧
        ∃ j, Live L A j (put x i u) ∧ changes L i j := by
  obtain ⟨A,c,b,t⟩ := v
  have same (r) (p : ticket L A r x = 1) : r=i :=
    unique_first ⟨A,c,b,t⟩ (first (show Witness L r x from ⟨A,c,b,p⟩)).2.1
  obtain ⟨_,_,r,_,q,h⟩ := blocked cov b
  obtain ⟨m,j,k,_,_,_,ne,g,y,z⟩ := two_targets cov b
  rw [same r q] at h; rw [same m g] at y z
  exact ⟨A,c,⟨j,k,ne,y,z⟩,h⟩

noncomputable def marked (L : List (Box d)) (x : Window d) :=
  if ∃ i, Witness L i x then 1 else 0

theorem distinct_rows (L : List (Box d)) : sumI (rows L) = census 1 1 (marked L) := by
  have e (y) : sumI (fun i => flag L i y) = marked L y := by
    by_cases a : ∃ i, Witness L i y
    · rw [marked,ite_eq_left a]
      obtain ⟨i,v⟩ := a
      have row (j) : flag L j y = (if j=i then 1 else 0) := by
        by_cases p : j=i
        · subst j; simp [flag,v]
        have n : ¬ Witness L j y := fun t => p (unique_first v (first t).2.1)
        simp [flag,n,p]
      rw [funext row,sumI_delta]
    have no (j) : ¬ Witness L j y := fun t => a ⟨j,t⟩
    simp [flag,no,marked,sumI_zero]
  unfold rows; rw [← census_sumI 1 1 (flag L),funext e]

noncomputable def tiedPay (L : List (Box d)) (x : Window d) :=
  if count L x = 0 ∧ 2 ≤ deg L x then
    (if deg L x = 2 then 90 else 60 * deg L x) else 0

theorem joint_count (cov : Double L) (five : Five L) :
    300 * 4^d + 5 * census 1 1 (cash L) + census 1 1 (tiedPay L) ≤
      300 * (2^d * L.length) + 60 * census 1 1 (marked L) := by
  have row (y) : tiedPay L y + sumI (fun i => rebate L i y) = 5 * tie L y := by
    simp only [rebate,sumI_mul]
    change tiedPay L y + fee L y * deg L y = _
    unfold tiedPay tie fee
    split
    · split <;> omega
    simp
  have t := congrArg (census 1 1) (funext row)
  rw [census_add,census_sumI 1 1 (rebate L),census_mul] at t
  have q := sumI_mono (fun i => floor_le L (score L) (i:=i) (j:=i) rfl)
  have s : sumI (score L) = 60 * census 1 1 (marked L) +
      sumI (fun i => census 1 1 (rebate L i)) := by
    unfold score; rw [sumI_add,sumI_mul,distinct_rows]
  rw [s] at q
  have h := minimum_score cov five
  unfold reserveTotal at h; omega

end Ternary.Active.Refine.Cascade.ForkCount
