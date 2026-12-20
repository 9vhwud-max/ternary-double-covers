import Ternary.OuterRich

/-! A weighted plane is counted only once per pair of first axes.
The weights need not be constant on any unselected line. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

def Stays (L : List (Box d)) (A : Fin d → Prop) (K : Window d → Nat) :=
  ∀ i x, First L A i x → ∀ u, K (put x i u) = K x

def QuietCut (L : List (Box d)) (A : Fin d → Prop) :=
  ∀ a b, A a → ¬ A b → ¬changes L a b ∧ ¬changes L b a

theorem first_other (p : First L A i x) (e : field L j x % 2 = 1)
    (stop : ∀ a, A a → ¬ changes L j a) (v : Cut) : First L A i (put x j v) := by
  have t (a) (m : A a) : field L a (put x j v) % 2 = field L a x % 2 :=
    Classical.byContradiction (fun ne => stop a m ⟨x,v,e,ne⟩)
  exact ⟨p.1,(t i p.1).trans p.2.1,fun a m o => p.2.2 a m ((t a m).symm.trans o)⟩

theorem active_along (h : field L i x % 2 = 1)
    (stop : ∀ a, A a → ¬ changes L i a) (v : Cut) : active L A (put x i v) = active L A x := by
  have t (a) (m : A a) : field L a (put x i v) % 2 = field L a x % 2 :=
    Classical.byContradiction (fun ne => stop a m ⟨x,v,h,ne⟩)
  have a : (∃ j, A j ∧ field L j (put x i v) % 2 = 1) ↔
      (∃ j, A j ∧ field L j x % 2 = 1) := by
    constructor
    · rintro ⟨j,m,o⟩; exact ⟨j,m,(t j m).symm.trans o⟩
    · rintro ⟨j,m,o⟩; exact ⟨j,m,(t j m).trans o⟩
  simp only [active,a]

noncomputable def headBit (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  if First L A i x then 1 else 0

private theorem pin4 (a : Cut) (b : Nat) :
    sum4 (fun v => if v=a then b else 0) = b := by
  cases a with
  | none => simp [sum4,sum3]
  | some v =>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [sum4,sum3]

private theorem recenter (f : Window d → Nat) (ne : i ≠ j) (x : Window d) (u v : Cut) :
    allAt i (allAt j f) (put (put x i u) j v) = allAt i (allAt j f) x := by
  simp only [allAt,sum4,sum3,put_comm (put x i u) j i _ _ (Ne.symm ne),put_twice]

private theorem plane_weight (f g : Window d → Nat) (ne : i ≠ j)
    (bound : ∀ x, f x ≠ 0 → (∀ u v, f (put (put x i u) j v) ≠ 0 →
       u = axis x i ∧ v = axis x j) ∧ 6 * f x ≤ allAt i (allAt j g) x) :
    6*census 1 1 f ≤ census 1 1 g := by
  have a (x : Window d) : 6*allAt i (allAt j f) x ≤ allAt i (allAt j g) x := by
    by_cases ex : ∃ u v, f (put (put x i u) j v) ≠ 0
    · obtain ⟨u,v,m⟩ := ex
      rw [←recenter f ne x u v,←recenter g ne x u v]
      let y := put (put x i u) j v
      obtain ⟨uniq,price⟩ := bound y m
      have r (a b : Cut) : f (put (put y i a) j b) =
          (if a=axis y i then if b=axis y j then f y else 0 else 0) := by
        by_cases p : a = axis y i
        · by_cases q : b = axis y j
          · subst a b; simp only [put_back,ite_true]
          simp only [ite_eq_left p,ite_eq_right q]
          exact Classical.byContradiction (fun n => q (uniq _ _ n).2)
        rw [ite_eq_right p]
        exact Classical.byContradiction (fun n => p (uniq _ _ n).1)
      have eq : allAt i (allAt j f) y = f y := by
        have step (a) : allAt j f (put y i a) = (if a=axis y i then f y else 0) := by
          rw [allAt]; simp only [r]
          by_cases p : a=axis y i
          · simp only [ite_eq_left p,pin4]
          simp [p,sum4,sum3]
        rw [allAt]; simp only [step,pin4]
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun n => 6*n) eq)) price
    have z (u v) : f (put (put x i u) j v) = 0 :=
      Classical.byContradiction fun p => ex ⟨u,v,p⟩
    simp only [allAt,sum4,sum3,z,Nat.add_zero,Nat.mul_zero,Nat.zero_le]
  have b := census_mono 1 1 a
  rw [census_mul,average,average,average,average] at b; omega

noncomputable def stamp (L : List (Box d)) (A B : Fin d → Prop)
    (C : Fin d → Fin d → Window d → Prop) (i j : Fin d) (x : Window d) :=
  if First L A i x ∧ First L B j x ∧ C i j x then 1 else 0

theorem pair_weight (safe : QuietCut L A) (sub : ∀ j, B j → ¬ A j)
    (sa : Stays L A K) (sb : Stays L B K)
    (C : Fin d → Fin d → Window d → Prop)
    (ok : ∀ {i j x}, A i → ¬ A j → C i j x →
      (∀ u v, C i j (put (put x i u) j v) → u = axis x i ∧ v = axis x j) ∧
      6 ≤ allAt i (allAt j (high L)) x) (i j : Fin d) :
    6*subtotal K (stamp L A B C i j) ≤ subtotal K
      (fun x => headBit L A i x * (headBit L B j x * high L x)) := by
  by_cases ne : i = j
  · subst j
    have z (x) : stamp L A B C i i x = 0 :=
      ite_eq_right (fun p => sub _ p.2.1.1 p.1.1)
    simp [subtotal,z,census_const]
  apply plane_weight _ _ ne
  intro x f
  have e (y) (q : K y * stamp L A B C i j y ≠ 0) :
      First L A i y ∧ First L B j y ∧ C i j y := by
    unfold stamp at q; split at q
    · assumption
    simp at q
  obtain ⟨a,b,c⟩ := e x f
  obtain ⟨uniq,bound⟩ := ok a.1 (sub _ b.1) c
  refine ⟨fun u v p => uniq u v (e _ p).2.2,?_⟩
  have sp : stamp L A B C i j x = 1 := ite_eq_left ⟨a,b,c⟩
  rw [sp,Nat.mul_one,Nat.mul_comm 6]
  apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
  have eq (u v : Cut) :
      let y := put (put x i u) j v
      K y * (headBit L A i y * (headBit L B j y * high L y)) = K x * high L y := by
    have b' := first_other b a.2.1 (fun k m => (safe _ _ a.1 (sub k m)).1) u
    have a' := first_other (preserve a u) b'.2.1 (fun k m => (safe _ _ m (sub _ b.1)).2) v
    dsimp only
    rw [sb _ _ b',sa _ _ a,headBit,headBit,ite_eq_left a',ite_eq_left (preserve b' v)]
    simp
  simp only [allAt,sum4,sum3,eq,Nat.mul_add,Nat.le_refl]

end Ternary.Active.Refine.Cascade.Outer
