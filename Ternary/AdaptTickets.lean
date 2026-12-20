import Ternary.Adapt

/-! The first axes outside a width-four exterior give an
automatic line packing through all its unserved holes. -/
namespace Ternary.Active.Refine.Cascade.Adapt
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {k : Nat}
  {x : Window d} {i : Fin d}

noncomputable def ticket (L : List (Box d)) (A : Fin d → Prop)
    (i : Fin d) (x : Window d) :=
  Y L A x * owner L (fun j => ¬ A j) i x

theorem issued (cov : Double L) (a : Y L A x = 1) (z : count L x = 0) :
    ∃ i, First L (fun j => ¬ A j) i x ∧ ticket L A i x = 1 := by
  obtain ⟨j,_,o⟩ := starred cov z
  obtain ⟨i,p⟩ := locate (L:=L) (A:=fun k => ¬ A k) (x:=x)
    ⟨j,fun v => Y_eq.mp a ⟨j,v,o⟩,o⟩
  exact ⟨i,p,by simp [ticket,owner,a,emptyAt,z,bit,at_hole p z]⟩

theorem all_le {f g : Window d → Nat} (h : ∀ y, f y ≤ g y) :
    allAt i f x ≤ allAt i g x := by
  simp only [allAt,sum4,sum3]
  exact Nat.add_le_add (h _) (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _))

theorem all_ge (i : Fin d) (f : Window d → Nat) (x : Window d) (u : Cut) :
    f (put x i u) ≤ allAt i f x := by
  simp only [allAt,sum4,sum3]
  cases u with
  | none => omega
  | some v => rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem ticket_bound (cov : Double L) (x : Window d) (i : Fin d) :
    allAt i (ticket L A i) x ≤ bit L (fun j => ¬ A j) x i := by
  let B := fun j => ¬ A j
  have e : allAt i (owner L B i) x = bit L B x i := by
    by_cases p : Live L B i x
    · rw [only_one cov p]; simp [bit,p]
    have no (u : Cut) : ¬ Live L B i (put x i u) := by
      intro t
      have b := moved t (axis x i)
      rw [put_twice,put_back] at b
      exact p b
    simp [allAt,sum4,sum3,owner,bit,p,no]
  change allAt i (ticket L A i) x ≤ bit L B x i
  rw [← e]
  apply all_le
  intro y
  have := outside_odd (L:=L) (A:=A) y
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show Y L A y ≤ 1 by omega))
    (Nat.le_of_eq (Nat.one_mul _))

theorem congestion (cov : Double L) (w : ∀ i, ¬ A i → sumI (band L (fun j => ¬ A j) i) ≤ k)
    (x : Window d) : load (ticket L A) x ≤ k := by
  apply Nat.le_trans (sumI_mono (ticket_bound (A:=A) cov x))
  change degree L (fun j => ¬ A j) x ≤ k
  by_cases z : degree L (fun j => ¬ A j) x = 0
  · omega
  obtain ⟨i,p⟩ := some_live z
  exact Nat.le_trans (bounds p).2 (w i p.1.1)

theorem meets (cov : Double L) (a : Y L A x = 1) (z : count L x = 0) :
    1 ≤ load (ticket L A) x := by
  obtain ⟨i,_,p⟩ := issued cov a z
  have h := all_ge i (ticket L A i) x (axis x i)
  rw [put_back,p] at h
  exact Nat.le_trans h (sumI_ge (fun j => allAt j (ticket L A j) x) i)



theorem ticket_price (cov : Double L) (A : Fin d → Prop) :
    Invoice L 3 2 (load (ticket L A)) := by
  let F := ticket L A
  have t (y : Window d) : 3 * paid F (fun _ => 1) y ≤ 2 * paid F (count L) y := by
    unfold paid; rw [←sumI_mul,←sumI_mul]
    apply sumI_mono; intro j
    by_cases v : F j y = 0
    · simp [v]
    have h : Live L (fun k => ¬ A k) j y := by
      apply Classical.byContradiction; intro b
      simp [F,ticket,owner,bit,b] at v
    have b := odd_line_mass cov y j h.1.2.1
    change 3 * (F j y * 4) ≤ _
    rw [Nat.mul_left_comm 3,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have u := census_mono 1 1 t
  rw [census_mul,census_mul,exchange,exchange] at u
  simpa only [Invoice,subtotal,Nat.mul_one,F] using u

/-- Enough local reserve on one issued line per unserved hole pays
even the k-fold overlap cost. No cap on the component sizes. -/
theorem line_test (cov : Double L) (w : ∀ i, A i → sumI (band L A i) ≤ 4)
    (hk : 0 < k) (c : ∀ y, load (ticket L A) y ≤ k)
    (pay : ∀ x, Y L A x = 1 → count L x = 0 →
      ∃ i, ticket L A i x = 1 ∧ k*60 ≤ allAt i (bank L A) x) :
    2^d ≤ L.length := by
  refine Adapt.settle cov w hk (M:=ticket L A) (P:=bank L A)
    (fun y => Nat.mul_le_mul_right _ (c y)) ?_
  intro y a z
  obtain ⟨i,p,e⟩ := pay y a z
  unfold paid; apply Nat.le_trans _ (sumI_ge _ i)
  rw [p,Nat.one_mul]; exact e

end Ternary.Active.Refine.Cascade.Adapt
