import Ternary.LeakPlane

/-! Charge each compatible crossing to its own selected plane, once
per pair of axes. The charge needs no stability outside that plane. -/
namespace Ternary.Active.Refine.Cascade.Leak
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {i j : Fin d} {K : Window d → Nat}

def Admissible (L : List (Box d)) (A B : Fin d → Prop) (i j : Fin d) (x : Window d) :=
  Clean L i j x ∧ Compatible L A B i j x

noncomputable def pairsAt (L : List (Box d)) (A B : Fin d → Prop) (x : Window d) :=
  sumI (fun i => sumI (fun j => stamp L A B (Admissible L A B) i j x))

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

theorem weighted (cov : Double L) (sub : ∀ j, B j → ¬ A j)
    (sa : Stays L A K) (sb : Stays L B K)
    (i j : Fin d) :
    6*subtotal K (stamp L A B (Admissible L A B) i j) ≤ subtotal K
      (fun x => headBit L A i x * (headBit L B j x * high L x)) := by
  by_cases ne : i = j
  · subst j
    have z (x) : stamp L A B (Admissible L A B) i i x = 0 :=
      ite_eq_right (fun p => sub _ p.2.1.1 p.1.1)
    simp [subtotal,z,census_const]
  apply plane_weight _ _ ne
  intro x f
  have e (y) (q : K y * stamp L A B (Admissible L A B) i j y ≠ 0) :
      First L A i y ∧ First L B j y ∧ Admissible L A B i j y := by
    unfold stamp at q; split at q
    · assumption
    simp at q
  obtain ⟨a,b,c⟩ := e x f
  have bound := cross_high cov ne c.2.mixed c.1
  refine ⟨fun u v p => cross_unique cov ne c.2.mixed c.1 (e _ p).2.2.1,?_⟩
  have sp : stamp L A B (Admissible L A B) i j x = 1 := ite_eq_left ⟨a,b,c⟩
  rw [sp,Nat.mul_one,Nat.mul_comm 6]
  apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
  have eq (u v : Cut) :
      let y := put (put x i u) j v
      K y * (headBit L A i y * (headBit L B j y * high L y)) = K x * high L y := by
    have b' := c.2.along_i u
    have a' : First L A i (put (put x i u) j v) := by
      rw [put_comm _ _ _ _ _ ne]
      exact preserve (c.2.along_j v) u
    dsimp only
    rw [sb _ _ b',sa _ _ a,headBit,headBit,ite_eq_left a',ite_eq_left (preserve b' v)]
    simp
  simp only [allAt,sum4,sum3,eq,Nat.mul_add,Nat.le_refl]

private theorem commute (K : Window d → Nat) (F : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => F i x)) = sumI (fun i => subtotal K (F i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * F i c)

theorem budget (cov : Double L) (wa : Width L A 5) (wb : Width L B 5)
    (sub : ∀ j, B j → ¬A j)
    (sa : Stays L A K) (sb : Stays L B K) :
    6*subtotal K (pairsAt L A B) ≤ 25*subtotal K (high L) := by
  let m := stamp L A B (Admissible L A B)
  let r (i j) (x : Window d) := headBit L A i x * (headBit L B j x * high L x)
  have p (i j) : 6*subtotal K (m i j) ≤ subtotal K (r i j) :=
    weighted cov sub sa sb i j
  have t (i) : 6*subtotal K (fun x => sumI (fun j => m i j x)) ≤
      subtotal K (fun x => sumI (fun j => r i j x)) := by
    rw [commute K (m i),commute K (r i)]
    simpa only [sumI_mul] using sumI_mono (p i)
  have u := sumI_mono t
  rw [sumI_mul,←commute K (fun i x => sumI (fun j => m i j x)),
    ←commute K (fun i x => sumI (fun j => r i j x))] at u
  apply Nat.le_trans u
  unfold subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  rw [Nat.mul_left_comm 25]
  apply Nat.mul_le_mul_left
  have b : sumI (fun j => headBit L B j x * high L x) ≤ 5*high L x := by
    simp only [Nat.mul_comm _ (high L x),sumI_mul]
    exact Nat.mul_le_mul_left _ (first_bound wb x)
  simp only [r,sumI_mul]
  have a := Nat.mul_le_mul_right (sumI (fun j => headBit L B j x * high L x)) (first_bound wa x)
  simp only [Nat.mul_comm (headBit L A _ x),sumI_mul]
  rw [Nat.mul_comm]
  exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left 5 b) (by omega))

end Ternary.Active.Refine.Cascade.Leak
