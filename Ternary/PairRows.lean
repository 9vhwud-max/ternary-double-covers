import Ternary.PairCost
import Ternary.PairGrid

namespace Ternary.Active.Refine.Cascade.Pair
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
  {H : Window d → Nat}

structure Frame (L : List (Box d)) (A : Fin d → Prop) (H : Window d → Nat)
    (i j : Fin d) : Prop where
  bin : ∀ x, H x ≤ 1
  same : ∀ k, ¬A k → ∀ x u, H (put x k u) = H x
  fixed : ∀ k, ¬A k → k ≠ i → k ≠ j → ∀ x, H x ≠ 0 → ∀ u, Y L A (put x k u) = Y L A x
  bad : ∀ x, H x ≠ 0 → ∃ u v, Y L A (put (put x i u) j v) = 0

theorem Frame.swap (f : Frame L A H i j) (ne : i ≠ j) : Frame L A H j i := by
  refine ⟨f.bin,f.same,fun k b a c => f.fixed k b c a,?_⟩
  intro x h
  obtain ⟨u,v,s⟩ := f.bad x h
  exact ⟨v,u,by rw [put_comm _ _ _ _ _ ne.symm,s]⟩

noncomputable section

def full (L : List (Box d)) (A : Fin d → Prop) (k : Fin d) (x : Window d) :=
  if ∀ u, Y L A (put x k u) = 1 then 1 else 0

def paid (L : List (Box d)) (A : Fin d → Prop) (H : Window d → Nat)
    (i j : Fin d) (x : Window d) :=
  H x * fee (axis x i) (axis x j) (full L A j x) (full L A i x)

def row (L : List (Box d)) (A : Fin d → Prop) (H : Window d → Nat)
    (i j : Fin d) (x : Window d) :=
  if axis x i = none then 0 else H x * full L A j x

def cell (L : List (Box d)) (A : Fin d → Prop) (H : Window d → Nat)
    (i j : Fin d) (x : Window d) :=
  if paid L A H i j x = 0 then H x * Y L A x else 0

theorem full_self (L : List (Box d)) (A : Fin d → Prop) (j : Fin d) (x : Window d) (u) :
    full L A j (put x j u) = full L A j x := by simp only [full,put_twice]

theorem bounded (L : List (Box d)) (A : Fin d → Prop) (j : Fin d) (x : Window d) :
    full L A j x ≤ Y L A x := by
  unfold full
  split
  · next h => simpa only [put_back] using Nat.le_of_eq (h (axis x j)).symm
  omega

theorem changed {x : Window d} (e : full L A j x ≠ 1) : ∃ u, Y L A (put x j u) = 0 := by
  apply Classical.byContradiction; intro no
  apply e
  apply ite_eq_left
  intro u
  have : Y L A (put x j u) ≠ 0 := fun a => no ⟨u,a⟩
  have := outside_odd (L:=L) (A:=A) (put x j u)
  omega

private theorem agree (f : Frame L A H i j) {k : Fin d}
    (b : ¬A k) (ni : k ≠ i) (nj : k ≠ j) (aj : ¬A j)
    (x) (pos : H x ≠ 0) (u) : full L A j (put x k u) = full L A j x := by
  have eq (v) : Y L A (put (put x k u) j v) = Y L A (put x j v) := by
    rw [put_comm _ _ _ _ _ nj]
    exact f.fixed k b ni nj _ (by rw [f.same j aj]; exact pos) u
  simp only [full,eq]

private theorem row_stay (f : Frame L A H i j) (aj : ¬A j)
    (k) (b : ¬A k) (ni : k ≠ i) (x) (u) :
    row L A H i j (put x k u) = row L A H i j x := by
  simp only [row,axis_put_other _ _ _ _ ni,f.same k b]
  by_cases e : H x = 0
  · simp [e]
  by_cases a : k=j
  · subst k; rw [full_self]
  rw [agree f b ni a aj x e]

private theorem cell_stay (f : Frame L A H i j) (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j)
    (k) (b : ¬A k) (ni : k ≠ i) (nj : k ≠ j) (x) (u) :
    cell L A H i j (put x k u) = cell L A H i j x := by
  simp only [cell,paid,axis_put_other _ _ _ _ ni,axis_put_other _ _ _ _ nj,f.same k b]
  by_cases e : H x = 0
  · simp [e]
  simp only [agree f b ni nj aj x e,agree (f.swap ne) b nj ni ai x e,f.fixed k b ni nj x e]
  split
  · apply Eq.symm; apply ite_eq_left; assumption
  · apply Eq.symm; apply ite_eq_right; assumption

private theorem safe {x : Window d} (p : cell L A H i j x ≠ 0) :
    (axis x i ≠ none ∨ ∃ u, Y L A (put x i u) = 0) ∧
    (axis x j ≠ none ∨ ∃ u, Y L A (put x j u) = 0) := by
  unfold cell paid at p
  split at p
  · next z =>
    have a : fee (axis x i) (axis x j) (full L A j x) (full L A i x) = 0 :=
      (Nat.mul_eq_zero.mp z).resolve_left fun e => p (by rw [e,Nat.zero_mul])
    constructor
    · by_cases h : axis x i = none
      · exact .inr (changed (fun e => by simp [fee,h,e] at a))
      exact .inl h
    · by_cases h : axis x j = none
      · exact .inr (changed (fun e => by by_cases g : axis x i = none <;> simp [fee,h,e,g] at a))
      exact .inl h
  contradiction

private theorem costs (f : Frame L A H i j) (x) :
    row L A H i j x + cell L A H i j x ≤ H x * Y L A x ∧
    22*(H x * Y L A x) ≤ 21*row L A H i j x + 22*cell L A H i j x + paid L A H i j x := by
  have := f.bin x
  have := bounded L A j x
  have := outside_odd (L:=L) (A:=A) x
  rcases (show H x = 0 ∨ H x = 1 by omega) with t|t
  · simp [row,cell,paid,t]
  simp only [row,cell,paid,fee,t,Nat.one_mul]
  repeat' first | split | omega

theorem orientation (cov : Double L) (five : size A = 5)
    (shield : Shield L A H) (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j)
    (f : Frame L A H i j) :
    22 * subtotal H (Y L A) ≤ 16 * subtotal (fun x => H x * Y L A x) (count L)
      + census 1 1 (paid L A H i j) := by
  have sub (x) : row L A H i j x + cell L A H i j x ≤ Y L A x :=
    Nat.le_trans (costs f x).1 (by simpa using Nat.mul_le_mul_right (Y L A x) (f.bin x))
  have a := row_cost (K:=row L A H i j) cov five ai (fun x => by have := sub x; omega)
    (row_stay f aj) (fun x p z => p (by simp [row,z]))
  have guarded : Shield L A (cell L A H i j) := by
    intro k b x p
    exact shield k b x (fun z => p (by simp [cell,z]))
  have b := cell_cost (K:=cell L A H i j) cov five guarded ai aj ne (fun x => by have := sub x; omega)
    (cell_stay f ai aj ne) (fun _ p => (safe p).1) (fun _ p => (safe p).2)
  have c := census_mono 1 1 (fun x => (costs f x).2)
  have t := census_mono 1 1 (fun x => Nat.mul_le_mul_right (count L x) (costs f x).1)
  simp only [Nat.add_mul,census_add] at t
  rw [census_mul,census_add,census_add,census_mul,census_mul] at c
  unfold Invoice subtotal at a b
  simp only [subtotal]
  omega

end
end Ternary.Active.Refine.Cascade.Pair
