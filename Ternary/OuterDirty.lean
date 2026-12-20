import Ternary.OuterRich

/-! Count each exterior hole and direction with at least one heavy
child. A witness forces a second heavy child on the very same line. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d} {x : Window d}

def Dirty (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  First L A i x ∧ count L x = 0 ∧ ∃ u, 4 ≤ count L (put x i u)

theorem first_bound_of {s : Nat} (hw : ∀ i, A i → sumI (band L A i) ≤ s) (x : Window d) :
    sumI (fun i => if First L A i x then 1 else 0) ≤ s := by
  by_cases e : ∃ i, First L A i x
  · obtain ⟨i,p⟩ := e
    apply Nat.le_trans _ (hw i p.1)
    apply sumI_mono; intro j
    split
    · rename_i q
      have h := Nat.le_antisymm (p.2.2 j q.1 q.2.1) (q.2.2 i p.1 p.2.1)
      simp [band,q.1,component,same_component h]
    exact Nat.zero_le _
  have no (i) : ¬First L A i x := fun h => e ⟨i,h⟩
  simp [no,sumI_zero]

theorem first_bound (hw : ∀ i, A i → sumI (band L A i) ≤ 5) (x : Window d) :
    sumI (fun i => if First L A i x then 1 else 0) ≤ 5 :=
  first_bound_of hw x

theorem dirty_heavy (cov : Double L) (q : Dirty L A i x) :
    2 ≤ allAt i (high L) x := by
  obtain ⟨p,z,u,t⟩ := q
  obtain ⟨b,c,v,_,_,perm⟩ := arrange (fun _ => 0) u
  let n s := count L (put x i s)
  let w s := carry L (put x i s)
  have line := (on_line cov i x u).1
  change 2 * n u ≤ sum4 n at line
  have odd := (line_carry L x i).trans p.2.1
  change sum4 w % 2 = 1 at odd
  have hole : 1 ≤ allAt i (emptyAt L) x := by
    obtain ⟨_,_,_,_,_,e⟩ := arrange (fun _ => 0) (axis x i)
    rw [allAt,←e,put_back,show emptyAt L x = 1 by simp [emptyAt,z]]
    omega
  have atq (s) : n s % 4 + 2*w s = 2 ∧
      ((n s = 0 ∧ emptyAt L (put x i s) = 1 ∧ high L (put x i s) = 0) ∨
       (n s = 2 ∧ emptyAt L (put x i s) = 0 ∧ high L (put x i s) = 0) ∨
       (4 ≤ n s ∧ emptyAt L (put x i s) = 0 ∧ high L (put x i s) = 1)) := by
    have a : n s % 4 + 2*w s = 2 := carry_formula cov _
    refine ⟨a,?_⟩
    unfold n at *
    unfold emptyAt high
    split <;> split <;> omega
  rw [allAt,←perm] at hole ⊢
  rw [←perm] at line odd
  change 4 ≤ n u at t
  have := atq u; have := atq b; have := atq c; have := atq v
  omega

theorem dirty_cap (cov : Double L) (i : Fin d) (x : Window d) :
    allAt i (fun y => if Dirty L A i y then 1 else 0) x ≤ if First L A i x then 1 else 0 := by
  split
  · rename_i p
    have bound (u) : (if Dirty L A i (put x i u) then 1 else 0) ≤
        emptyAt L (put x i u) := by
      split
      · rename_i t; simp [emptyAt,t.2.1]
      exact Nat.zero_le _
    exact Nat.le_trans (Nat.add_le_add (bound none)
      (Nat.add_le_add (Nat.add_le_add (bound (some 0)) (bound (some 1))) (bound (some 2))))
      (odd_unique cov i x p.2.1)
  rename_i e
  have no (u) : ¬Dirty L A i (put x i u) := by
    intro t
    apply e
    simpa only [put_twice,put_back] using preserve t.1 (axis x i)
  simp [allAt,sum4,sum3,no]

theorem dirty (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (K : Window d → Nat)
    (stable : ∀ i x, First L A i x → ∀ u, K (put x i u) = K x) :
    2 * subtotal K (fun x => sumI (fun i => if Dirty L A i x then 1 else 0)) ≤
      5 * subtotal K (high L) := by
  let D i x := if Dirty L A i x then 1 else 0
  let H x := K x * high L x
  let F (i : Fin d) (x) := K x * D i x
  let R (i : Fin d) (x) := H x * (if First L A i x then 1 else 0)
  have per (i) : 2*census 1 1 (F i) ≤ census 1 1 (R i) := by
    have a (x) : 2 * F i x ≤ D i x * allAt i H x := by
      by_cases p : Dirty L A i x
      · have b : allAt i H x = K x * allAt i (high L) x := by
          simp only [H,allAt,sum4,sum3,stable i x p.1,Nat.mul_add]
        have y : D i x = 1 := ite_eq_left p
        rw [b,show F i x = K x by simp [F,y],y,Nat.one_mul,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (dirty_heavy cov p)
      simp [F,D,p]
    have b := census_mono 1 1 a
    rw [census_mul,line_swap] at b
    exact Nat.le_trans b (census_mono 1 1 (fun x =>
      Nat.mul_le_mul_left (H x) (dirty_cap (A:=A) cov i x)))
  have b := sumI_mono per
  rw [sumI_mul,←census_sumI 1 1 F,←census_sumI 1 1 R] at b
  have c (x) : sumI (fun i => R i x) ≤ 5 * H x := by
    unfold R; rw [sumI_mul,Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (first_bound hw x)
  have e := Nat.le_trans b (census_mono 1 1 c)
  rw [census_mul] at e
  simpa only [F,H,D,sumI_mul,subtotal] using e

end Ternary.Active.Refine.Cascade.Outer
