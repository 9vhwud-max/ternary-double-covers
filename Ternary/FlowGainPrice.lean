import Ternary.FlowGain

/-! Exact weighted exterior accounts and two feedback vertices. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

noncomputable def cost (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat)
    (x : Window d) (i : Fin d) := owner L A i x * allAt i (receipts L A C r i) x

noncomputable def pocket (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat)
    (x : Window d) :=
  sumI (cost L A C r x) - 9 * (active L A x * emptyAt L x) +
  (7 * (active L A x * occupied L x) - sumI (fun k => receipts L A C r k x))

private theorem remit (cov : Double L) (s : Stable L A K)
    (r : Fin d → Nat) (C : Fin d → Prop) (i : Fin d) :
    census 1 1 (fun x => K x * cost L A C r x i) = subtotal K (receipts L A C r i) := by
  let g x := K x * receipts L A C r i x
  have a (x) : K x * cost L A C r x i = owner L A i x * allAt i g x := by
    by_cases p : Live L A i x
    · simp only [cost,g,allAt,sum4,sum3,s i x p,Nat.mul_add]
      ac_rfl
    simp [cost,owner,Outer.bit,p]
  have b (x) : g x * allAt i (owner L A i) x = g x := by
    by_cases p : Live L A i x
    · rw [only_one cov p,Nat.mul_one]
    have t : ¬Free L A C r i x := fun z => p z.1
    simp [g,receipts,central,Outer.bit,p,edge,t]
  rw [funext a,line_swap,funext b]
  rfl

private theorem audit (cov : Double L) (n : Two L A C)
    (r : Fin d → Nat) (x : Window d) :
    9 * (active L A x * emptyAt L x) + pocket L A C r x +
      sumI (fun k => receipts L A C r k x) =
      7 * (active L A x * occupied L x) + toll L A C r x + sumI (cost L A C r x) := by
  have enough : 9 * (active L A x * emptyAt L x) ≤ sumI (cost L A C r x) := by
    have := outside_odd (L:=L) (A:=A) x
    by_cases z : count L x = 0
    · by_cases a : active L A x = 1
      · obtain ⟨i,p,b⟩ := collect cov n r a z
        apply Nat.le_trans _ (sumI_ge _ i)
        simpa [cost,owner,emptyAt,z,Outer.bit,p,a] using b
      simp [show active L A x = 0 by omega]
    simp [emptyAt,z]
  have paid : sumI (fun k => receipts L A C r k x) =
      occupied L x * (3 * centers L A C x + (7 - 3 * centers L A C x) * edges L A C r x) := by
    simp only [receipts,sumI_mul,sumI_add,centers,edges]
  unfold pocket toll
  rw [paid]
  by_cases z : count L x = 0
  · simp only [occupied,ite_eq_left z,Nat.zero_mul,Nat.mul_zero]; omega
  simp only [occupied,ite_eq_right z,Nat.one_mul,Nat.mul_one]
  by_cases a : active L A x = 1
  · have := cap (L:=L) n x
    have p := Nat.sub_add_cancel (show 3 * centers L A C x ≤ 7 by omega)
    by_cases h : edges L A C r x = 0
    · rw [h]; simp; omega
    have ge : 1 ≤ edges L A C r x := by omega
    rw [show (7 - 3 * centers L A C x) * edges L A C r x =
      (7 - 3 * centers L A C x) * (edges L A C r x - 1) + (7 - 3 * centers L A C x)
      by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ge]]
    omega
  have v (k) : ¬ Live L A k x := fun q => a (here q)
  have t (k) : ¬ Free L A C r k x := fun q => v _ q.1
  have f : central L A C x = fun _ => 0 := by funext k; simp [central,Outer.bit,v]
  have g : edge L A C r x = fun _ => 0 := by funext k; simp [edge,t]
  rw [centers,f,edges,g,sumI_zero]
  omega

theorem exterior (cov : Double L) (n : Two L A C) (s : Stable L A K) (r : Fin d → Nat) :
    9 * subtotal (fun x => K x * active L A x) (emptyAt L) + subtotal K (pocket L A C r) =
    7 * subtotal (fun x => K x * active L A x) (occupied L) + subtotal K (toll L A C r) := by
  let R (i : Fin d) (x : Window d) := K x * receipts L A C r i x
  let T (i : Fin d) (x : Window d) := K x * cost L A C r x i
  have tab (x : Window d) :
      9 * (K x * active L A x * emptyAt L x) + K x * pocket L A C r x + sumI (fun i => R i x) =
      7 * (K x * active L A x * occupied L x) + K x * toll L A C r x + sumI (fun i => T i x) := by
    have e := congrArg (fun v => K x * v) (audit cov n r x)
    simp only [Nat.mul_add] at e
    simp only [T,R,sumI_mul]
    rw [Nat.mul_assoc (K x),Nat.mul_left_comm 9,Nat.mul_assoc (K x) (active L A x) (occupied L x),Nat.mul_left_comm 7]
    exact e
  have a := congrArg (census 1 1) (funext tab)
  rw [census_add,census_add,census_add,census_add,census_mul,census_mul,
    census_sumI 1 1 R,census_sumI 1 1 T] at a
  have b : sumI (fun i => census 1 1 (T i)) = sumI (fun i => census 1 1 (R i)) :=
    congrArg sumI (funext (remit cov s r C))
  rw [b] at a
  exact Nat.add_right_cancel a

def Ordered (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat) :=
  ∀ i j, A i → A j → ¬ C i → ¬ C j → rank L i = rank L j → i ≠ j →
    (r i < r j ∧ ¬ changes L j i) ∨ (r j < r i ∧ ¬ changes L i j)

theorem overlap (p : Free L A C r i x) (q : Free L A C r j x) (lt : r j < r i) :
    changes L i j := by
  obtain ⟨u,z,_,first⟩ := p.2.2
  refine ⟨x,u,p.1.1.2.1,?_⟩
  intro e
  have m : First L A j (put x i u) :=
    ⟨q.1.1.1,e.trans q.1.1.2.1,fun k a o => by rw [equal p.1 q.1]; exact (moved p.1 u).1.2.2 k a o⟩
  exact Nat.not_le_of_lt lt (first j (at_hole m z))

theorem no_toll (o : Ordered L A C r) (x : Window d) : toll L A C r x = 0 := by
  have u : edges L A C r x ≤ 1 := by
    by_cases e : ∃ i, Free L A C r i x
    · obtain ⟨i,p⟩ := e
      have row (j) : edge L A C r x j ≤ if j=i then 1 else 0 := by
        by_cases h : j=i
        · subst j; simp [edge,p]
        by_cases q : Free L A C r j x
        · rcases o j i q.1.1.1 p.1.1.1 q.2.1 p.2.1 (equal p.1 q.1) h with t|t
          · exact (t.2 (overlap p q t.1)).elim
          exact (t.2 (overlap q p t.1)).elim
        simp [edge,q]
      have h := sumI_mono row
      rw [sumI_delta] at h
      exact h
    have v (i) : ¬ Free L A C r i x := fun h => e ⟨i,h⟩
    have f : edge L A C r x = fun _ => 0 := by funext k; simp [edge,v]
    simp [edges,f,sumI_zero]
  simp [toll,Nat.sub_eq_zero_of_le u]

end Ternary.Active.Refine.Cascade.Flow
