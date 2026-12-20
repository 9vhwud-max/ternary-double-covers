import Ternary.Basin
import Ternary.AdaptTickets

/-! Two central directions in each rank. Other directions need not form
small components. We price collisions, not peripheral lines wholesale. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

noncomputable def member (L : List (Box d)) (A C : Fin d → Prop) (i j : Fin d) :=
  if A j ∧ C j ∧ rank L j = rank L i then 1 else 0

def Two (L : List (Box d)) (A C : Fin d → Prop) :=
  ∀ i, A i → sumI (member L A C i) ≤ 2

noncomputable def central (L : List (Box d)) (A C : Fin d → Prop)
    (x : Window d) (i : Fin d) := if C i then Outer.bit L A x i else 0

noncomputable def centers (L : List (Box d)) (A C : Fin d → Prop)
    (x : Window d) := sumI (central L A C x)

def Free (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat)
    (i : Fin d) (x : Window d) :=
  Live L A i x ∧ ¬ C i ∧ ∃ u, count L (put x i u) = 0 ∧ centers L A C (put x i u) = 0 ∧
    ∀ j, Live L A j (put x i u) → r i ≤ r j

noncomputable def edge (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (x : Window d) (i : Fin d) :=
  if Free L A C r i x then 1 else 0

noncomputable def edges (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (x : Window d) := sumI (edge L A C r x)

noncomputable def toll (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (x : Window d) :=
  occupied L x * ((7 - 3 * centers L A C x) * (edges L A C r x - 1))

noncomputable def receipts (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (i : Fin d) (x : Window d) :=
  occupied L x * (3 * central L A C x i + (7 - 3 * centers L A C x) * edge L A C r x i)

theorem equal (p : Live L A i x) (q : Live L A j x) : rank L j = rank L i :=
  Nat.le_antisymm (q.1.2.2 i p.1.1 p.1.2.1) (p.1.2.2 j q.1.1 q.1.2.1)

theorem cap (n : Two L A C) (x : Window d) : centers L A C x ≤ 2 := by
  by_cases ex : ∃ i, Live L A i x
  · obtain ⟨i,p⟩ := ex
    apply Nat.le_trans _ (n i p.1.1)
    apply sumI_mono; intro j
    by_cases h : Live L A j x
    · simp [central,Outer.bit,h,member,h.1.1,equal p h]
    simp [central,Outer.bit,h]
  have z (j) : ¬Live L A j x := fun p => ex ⟨j,p⟩
  have nil : central L A C x = (fun _ => 0) := by funext k; simp [central,Outer.bit,z]
  simp [centers,nil,sumI_zero]

theorem none_center (b : centers L A C x = 0) (p : Live L A i x) : ¬ C i := by
  intro c
  have t := sumI_ge (central L A C x) i
  change _ ≤ centers L A C x at t
  simp [central,c,Outer.bit,p,b] at t

private theorem twice (n : Two L A C) (p : Live L A i x)
    (z : count L x = 0) (b : centers L A C x = 0) :
    allAt i (centers L A C) x ≤ 4 := by
  have limb (j) : allAt i (fun y => central L A C y j) x ≤ 2 * member L A C i j := by
    by_cases ex : ∃ u, C j ∧ Live L A j (put x i u)
    · obtain ⟨u,c,q⟩ := ex
      have e := equal (moved p u) q
      have m : member L A C i j = 1 := ite_eq_left ⟨q.1.1,c,e⟩
      have off : field L j x % 2 ≠ 1 := by
        intro g
        have a : First L A j x := ⟨q.1.1,g,fun k h o => by rw [e]; exact p.1.2.2 k h o⟩
        exact none_center b (at_hole a z) c
      have ne : j ≠ i := fun f => none_center b p (f ▸ c)
      have small (v) : central L A C (put x i v) j ≤ field L j (put x i v) % 2 := by
        by_cases k : Live L A j (put x i v)
        · simp [central,c,Outer.bit,k,k.1.2.1]
        simp [central,Outer.bit,k]
      have h := field_line L x j i ne
      have a := small none; have d₀ := small (some 0)
      have d₁ := small (some 1); have d₂ := small (some 2)
      have f : field L j (put x i (axis x i)) % 2 = 0 := by rw [put_back]; omega
      rw [m]; simp only [sum3,allAt,sum4] at h ⊢
      cases eq : axis x i with
      | none => rw [eq] at f; omega
      | some v =>
        rw [eq] at f
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    have nil (u) : central L A C (put x i u) j = 0 := by
      by_cases c : C j
      · have t : ¬Live L A j (put x i u) := fun a => ex ⟨u,c,a⟩
        simp [central,Outer.bit,t]
      simp [central,c]
    simp [allAt,sum4,sum3,nil]
  have h := sumI_mono limb
  rw [sumI_mul] at h
  have := n i p.1.1
  simp only [allAt,sum4,sum3,centers,sumI_add] at h ⊢
  omega

private theorem length (cov : Double L) (p : Live L A i x) :
    allAt i (occupied L) x = 3 := by
  have h := only_one cov p
  have e (u) : owner L A i (put x i u) + occupied L (put x i u) = 1 := by
    simp [owner,Outer.bit,moved p,emptyAt,occupied]; split <;> simp
  have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
  simp only [allAt,sum4,sum3] at h ⊢
  omega

theorem select_free (a : active L A x = 1) (z : count L x = 0)
    (r : Fin d → Nat) :
    ∃ i, Live L A i x ∧ ∀ j, Live L A j x → r i ≤ r j := by
  obtain ⟨i,p⟩ := live_hole a z
  suffices ∀ n, (∃ k, Live L A k x ∧ r k = n) →
      ∃ i, Live L A i x ∧ ∀ j, Live L A j x → r i ≤ r j from this _ ⟨i,p,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨k,t,rfl⟩
    by_cases e : ∃ l, Live L A l x ∧ r l < r k
    · obtain ⟨l,h,c⟩ := e
      exact ih _ c ⟨l,h,rfl⟩
    exact ⟨k,t,fun j u => Nat.le_of_not_lt fun g => e ⟨j,u,g⟩⟩


theorem collect (cov : Double L) (n : Two L A C) (r : Fin d → Nat)
    (a : active L A x = 1) (z : count L x = 0) :
    ∃ i, Live L A i x ∧ 9 ≤ allAt i (receipts L A C r i) x := by
  by_cases b : centers L A C x = 0
  · obtain ⟨i,p,q⟩ := select_free a z r
    have v (u) : Free L A C r i (put x i u) := by
      refine ⟨moved p u,none_center b p,axis x i,?_⟩
      rw [put_twice,put_back]; exact ⟨z,b,q⟩
    have bound (u) : 7 * occupied L (put x i u) ≤
        receipts L A C r i (put x i u) + 3 * centers L A C (put x i u) := by
      simp only [receipts,edge,ite_eq_left (v u),Nat.mul_one]
      unfold occupied; split <;> simp <;> omega
    have g := length cov p
    have t := twice n p z b
    have := bound none; have := bound (some 0); have := bound (some 1); have := bound (some 2)
    refine ⟨i,p,?_⟩
    simp only [allAt,sum4,sum3] at g t ⊢
    omega
  have e : ∃ i, C i ∧ Live L A i x := by
    apply Classical.byContradiction; intro no
    have t : central L A C x = fun _ => 0 := by
      funext k
      by_cases c : C k
      · have u : ¬ Live L A k x := fun q => no ⟨k,c,q⟩
        simp [central,Outer.bit,u]
      simp [central,c]
    exact b (by rw [centers,t,sumI_zero])
  obtain ⟨i,c,p⟩ := e
  have nil (u) : ¬Free L A C r i (put x i u) := fun h => h.2.1 c
  refine ⟨i,p,?_⟩
  have g := length cov p
  simp only [allAt,sum4,sum3] at g
  simp [allAt,sum4,sum3,receipts,central,c,Outer.bit,moved p,edge,nil]
  omega

end Ternary.Active.Refine.Cascade.Flow
