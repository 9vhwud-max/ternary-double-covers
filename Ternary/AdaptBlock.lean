import Ternary.AdaptCut

/-! Blocked tickets have three light crossings and force at least
two different exterior targets of the issuing axis. -/
namespace Ternary.Active.Refine.Cascade.Adapt
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}
  {x : Window d} {i j : Fin d}

theorem blocked (cov : Double L) (b : stuck L A x ≠ 0) :
    Y L A x = 1 ∧ count L x = 0 ∧
    ∃ i, First L (fun j => ¬ A j) i x ∧ ticket L A i x = 1 ∧
    ∀ u, 0 < count L (put x i u) →
      count L (put x i u) = 2 ∧
      ∃ j, Live L A j (put x i u) ∧ changes L i j := by
  have h : paid (ticket L A) (bank L A) x < 60 * need L A x := by
    unfold stuck at b; split at b
    · assumption
    contradiction
  have z : count L x = 0 := by
    by_cases e : count L x = 0
    · exact e
    simp [need,emptyAt,e] at h
  have a : Y L A x = 1 := by
    have := outside_odd (L:=L) (A:=A) x
    simp [need,emptyAt,z] at h; omega
  obtain ⟨i,t,p⟩ := issued cov a z
  refine ⟨a,z,i,t,p,?_⟩
  have r := sumI_ge (fun j => ticket L A j x * allAt j (bank L A) x) i
  rw [p,Nat.one_mul] at r
  change _ ≤ paid _ _ _ at r
  simp [need,a,emptyAt,z] at h
  intro u pos
  let y := put x i u
  change 0 < count L y at pos
  have low : bank L A y < 60 := Nat.lt_of_le_of_lt (Nat.le_trans (all_ge _ _ _ _) r) h
  have m : count L y % 4 + 2 * carry L y = 2 := carry_formula cov _
  unfold bank at low
  have v : active L A y = 1 := by
    have := outside_odd (L:=L) (A:=A) y
    by_cases o : Y L A y = 1
    · rw [o,Nat.one_mul] at low; omega
    omega
  have light : count L y = 2 := by
    by_cases q : 4 ≤ count L y
    · have := heavy_bonus v q; omega
    omega
  have nonzero : degree L A y ≠ 0 := by
    intro e
    have := idle_bonus v e; omega
  obtain ⟨j,g⟩ := some_live nonzero
  have off : field L j x % 2 ≠ 1 := fun o => Y_eq.mp a ⟨j,g.1.1,o⟩
  exact ⟨light,j,g,x,u,t.2.1,fun q => off (q.symm.trans g.1.2.1)⟩

def Contact (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i j : Fin d) :=
  changes L i j ∧ ∃ u, count L (put x i u) = 2 ∧ Live L A j (put x i u)

theorem two_targets (cov : Double L) (b : stuck L A x ≠ 0) :
    ∃ i j k, ¬ A i ∧ A j ∧ A k ∧ j ≠ k ∧
      ticket L A i x = 1 ∧ Contact L A x i j ∧ Contact L A x i k := by
  obtain ⟨a,z,i,t,p,h⟩ := blocked cov b
  obtain ⟨u,v,r,_,_,perm⟩ := arrange (fun _ => 0) (axis x i)
  have e := odd_unique cov i x t.2.1
  rw [allAt,←perm,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at e
  have pos (w : Cut) (q : emptyAt L (put x i w) = 0) : 0 < count L (put x i w) := by
    unfold emptyAt at q; split at q <;> omega
  obtain ⟨lu,j,g,dj⟩ := h u (pos _ (by omega))
  obtain ⟨lv,k,f,dk⟩ := h v (pos _ (by omega))
  obtain ⟨lr,l,s,dl⟩ := h r (pos _ (by omega))
  have cj : Contact L A x i j := ⟨dj,u,lu,g⟩
  by_cases jk : j=k
  · subst k
    by_cases jl : j=l
    · subst l
      have ne : j ≠ i := fun eq => t.1 (eq ▸ g.1.1)
      let F w := field L j (put x i w) % 2
      have par : sum4 F % 2 = 0 := by
        have q := field_line L x j i ne
        simp only [sum4,sum3,F] at *; omega
      have no : field L j x % 2 ≠ 1 := fun o => Y_eq.mp a ⟨j,g.1.1,o⟩
      rw [←perm] at par
      simp only [F,put_back,g.1.2.1,f.1.2.1,s.1.2.1] at par
      omega
    exact ⟨i,j,l,t.1,g.1.1,s.1.1,jl,p,cj,dl,r,lr,s⟩
  exact ⟨i,j,k,t.1,g.1.1,f.1.1,jk,p,cj,dk,v,lv,f⟩

theorem clear (cov : Double L) (c : Cut41 L A)
    (safe : ∀ x i j k, ¬ A i → A j → A k → ticket L A i x = 1 →
      Contact L A x i j → Contact L A x i k → j = k) : 2^d ≤ L.length := by
  have t (y) : stuck L A y = 0 := by
    apply Classical.byContradiction; intro b
    obtain ⟨i,j,k,n,a,s,d,p,q,r⟩ := two_targets cov b
    exact d (safe y i j k n a s p q r)
  apply enough cov c
  rw [funext t,census_const,Nat.zero_mul,Nat.mul_zero]; exact Nat.zero_le _

theorem deficit (cov : Double L) (c : Cut41 L A) (sm : L.length ≤ 2^d) :
    2^d * (2^d - L.length) ≤ census 1 1 (stuck L A) := by
  have e := obstruction cov c
  have y := Nat.mul_le_mul_left (2^d) sm
  rw [Nat.mul_sub,← Nat.mul_pow,show 2*2=4 by decide]
  rw [← Nat.mul_pow,show 2*2=4 by decide] at y
  omega

end Ternary.Active.Refine.Cascade.Adapt
