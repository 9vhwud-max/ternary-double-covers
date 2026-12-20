import Ternary.IslandBudget

/-! Route exclusively through a prescribed subset of the axes.
A weight need only be constant along odd lines of that subset. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {A : Fin d → Prop}
  {x : Window d} {s : Nat}

noncomputable def active (L : List (Box d)) (A : Fin d → Prop) (x : Window d) := by
  classical
  exact if ∃ i, A i ∧ field L i x % 2 = 1 then 1 else 0

noncomputable def band (L : List (Box d)) (A : Fin d → Prop) (i j : Fin d) := by
  classical
  exact if A j then component L i j else 0

noncomputable def level (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) := by
  classical
  exact if A i then rank L i + 1 else 0

def First (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  A i ∧ field L i x % 2 = 1 ∧ ∀ j, A j → field L j x % 2 = 1 → rank L i ≤ rank L j

theorem locate (p : ∃ i, A i ∧ field L i x % 2 = 1) : ∃ i, First L A i x := by
  obtain ⟨i,a,g⟩ := p
  suffices ∀ n, (∃ j, A j ∧ field L j x % 2 = 1 ∧ rank L j = n) → ∃ j, First L A j x
    from this _ ⟨i,a,g,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨j,b,f,rfl⟩
    by_cases e : ∃ k, A k ∧ field L k x % 2 = 1 ∧ rank L k < rank L j
    · obtain ⟨k,c,h,t⟩ := e
      exact ih _ t ⟨k,c,h,rfl⟩
    exact ⟨j,b,f,fun k c h => Nat.le_of_not_lt fun t => e ⟨k,c,h,t⟩⟩

theorem preserve (p : First L A i x) (u : Cut) : First L A i (put x i u) := by
  refine ⟨p.1,by rw [field_self]; exact p.2.1,?_⟩
  intro j a g
  by_cases e : field L j x % 2 = 1
  · exact p.2.2 j a e
  exact ordered _ _ ⟨x,u,p.2.1,by omega⟩

private theorem level_eq (a : A i) (e : level L A j = level L A i) :
    A j ∧ rank L j = rank L i := by
  by_cases b : A j <;> simp [level,a,b] at *; exact e

theorem together (p : First L A i x) :
    First L A j x ↔ level L A j = level L A i ∧ field L j x % 2 = 1 := by
  constructor
  · intro q
    have e := Nat.le_antisymm (q.2.2 i p.1 p.2.1) (p.2.2 j q.1 q.2.1)
    exact ⟨by simp [level,p.1,q.1,e],q.2.1⟩
  rintro ⟨e,o⟩
  obtain ⟨a,t⟩ := level_eq p.1 e
  exact ⟨a,o,fun k b g => by rw [t]; exact p.2.2 k b g⟩

private def scale : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*scale n

private theorem scale_pos (n : Nat) : 0 < scale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

private theorem dvd_scale {n : Nat} (hn : 0 < n) (hu : n ≤ d) : n ∣ scale d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [scale]
    by_cases he : n=d+1
    · rw [he]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private noncomputable def fee (L : List (Box d)) (A : Fin d → Prop)
    (i : Fin d) (x : Window d) := by
  classical
  exact if First L A i x then scale d / many L (level L A) i x else 0

private theorem exact_fee (p : First L A i x) :
    1 ≤ many L (level L A) i x ∧ fee L A i x * many L (level L A) i x = scale d := by
  let g (j) := if level L A j = level L A i then field L j x % 2 else 0
  have lo : 1 ≤ sumI g := Nat.le_trans (by simp [g,p.2.1]) (sumI_ge g i)
  have hi : sumI g ≤ sumI (fun _ : Fin d => 1) := by
    apply sumI_mono; intro j; unfold g; split <;> omega
  have t (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih,Nat.add_comm]
  rw [t] at hi
  rw [fee,ite_eq_left p]
  exact ⟨lo,Nat.div_mul_cancel (dvd_scale lo hi)⟩

private theorem fees (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    sumI (fun i => fee L A i x) = scale d * active L A x := by
  classical
  by_cases h : ∃ i, A i ∧ field L i x % 2 = 1
  · obtain ⟨i,p⟩ := locate h
    have e : (fun j => fee L A j x) = (fun j => fee L A i x *
        (if level L A j = level L A i then field L j x % 2 else 0)) := by
      funext j
      by_cases q : First L A j x
      · obtain ⟨eq,odd⟩ := (together p).mp q
        have t : many L (level L A) j x = many L (level L A) i x := by
          change sumI (fun k => if level L A k = level L A j then field L k x % 2 else 0) =
            sumI (fun k => if level L A k = level L A i then field L k x % 2 else 0)
          rw [eq]
        simp [fee,p,q,t,eq,odd]
      rw [fee,ite_eq_right q]
      split
      · rename_i eq
        have : field L j x % 2 ≠ 1 := fun odd => q ((together p).mpr ⟨eq,odd⟩)
        rw [show field L j x % 2 = 0 by omega,Nat.mul_zero]
      rw [Nat.mul_zero]
    rw [e,sumI_mul,active,ite_eq_left h,Nat.mul_one]
    exact (exact_fee p).2
  have no (i) : ¬First L A i x := fun q => h ⟨i,q.1,q.2.1⟩
  simp [fee,no,active,h,sumI_zero]

private theorem bound (w : ∀ i, A i → sumI (band L A i) ≤ s+1) (p : First L A i x) :
    allAt i (many L (level L A) i) x ≤
      4*many L (level L A) i x + 2*(s*many L (level L A) i x) := by
  classical
  have row (j) : newPeer L (level L A) i x j + (if j=i then 1 else 0) ≤ band L A i j := by
    by_cases e : j=i
    · subst j; simp [newPeer,band,p.1,p.2.1,component,Path.nil]
    rw [ite_eq_right e,Nat.add_zero]
    unfold newPeer
    split
    · rename_i hz
      obtain ⟨a,t⟩ := level_eq p.1 hz.1
      simp [band,a,component,same_component t.symm]
    exact Nat.zero_le _
  have a := sumI_mono row
  rw [sumI_add,sumI_delta] at a
  have := w i p.1
  have q := Nat.mul_le_mul_left s (exact_fee p).1
  have := competitor (L:=L) (r:=level L A) x i
  omega

/-- At a selected hole, the three other positions have at most
(3+2*s)t tied selections in total. No bound on component size is imposed. -/
def LocalBudget (L : List (Box d)) (A : Fin d → Prop) (s : Nat) : Prop :=
  ∀ i x, First L A i x → count L x = 0 →
    allAt i (many L (level L A) i) x ≤
      4*many L (level L A) i x + 2*(s*many L (level L A) i x)

abbrev Quiet (L : List (Box d)) (A : Fin d → Prop) := LocalBudget L A 2

theorem local_of_width (w : ∀ i, A i → sumI (band L A i) ≤ s+1) : LocalBudget L A s :=
  fun _ _ p _ => bound w p

theorem local_of_peers (w : ∀ i x, First L A i x → count L x = 0 →
    sumI (newPeer L (level L A) i x) ≤ s*many L (level L A) i x) : LocalBudget L A s := by
  intro i x p z
  have := w i x p z
  have := competitor (L:=L) (r:=level L A) x i
  omega

private theorem line (h : Double L) (w : LocalBudget L A s)
    (p : First L A i x) :
    9 * allAt i (fun v => emptyAt L v * fee L A i v) x ≤
    (3+2*s) * allAt i (fun v => occupied L v * fee L A i v) x := by
  classical
  by_cases no : ∀ u, count L (put x i u) ≠ 0
  · simp [allAt,sum4,sum3,emptyAt,no]
  have odd := odd_unique h i x p.2.1
  let N (u) := 2 * occupied L (put x i u)
  have split : sum4 N + 2 * allAt i (emptyAt L) x = 8 := by
    have one (u : Cut) : N u + 2 * emptyAt L (put x i u) = 2 := by
      unfold N occupied emptyAt; split <;> decide
    have := one none; have := one (some 0); have := one (some 1); have := one (some 2)
    simp only [allAt,sum4,sum3] at *
    omega
  have six : sum4 N = 6 := by
    by_cases z : allAt i (emptyAt L) x = 0
    · exfalso
      apply no
      intro u he
      have e : emptyAt L (put x i u) = 1 := by simp [emptyAt,he]
      simp only [allAt,sum4,sum3] at z
      cases u with
      | none => omega
      | some a =>
        rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
    omega
  have cap (u) : 2*N u ≤ sum4 N ∧ N u % 2 = 0 := by
    rw [six]; unfold N occupied; split <;> decide
  have lim (u) (nz : N u = 0) :
      sum4 (fun v => many L (level L A) i (put x i v)) ≤
        4 * many L (level L A) i (put x i u) + 2 * (s * many L (level L A) i (put x i u)) := by
    have z : count L (put x i u) = 0 := by
      apply Classical.byContradiction; intro e
      simp [N,occupied,e] at nz
    simpa only [allAt,sum4,sum3,put_twice] using w i _ (preserve p u) z
  have k := zero_line N (fun u => fee L A i (put x i u))
    (fun v => many L (level L A) i (put x i v)) (scale d) s
    (fun u => exact_fee (preserve p u)) cap (by rw [six]) lim
  have plus (v) :
      emptyAt L v * fee L A i v + occupied L v * fee L A i v = fee L A i v := by
    unfold emptyAt occupied; split <;> simp
  have eq : allAt i (fun v => emptyAt L v * fee L A i v) x +
      allAt i (fun v => occupied L v * fee L A i v) x = allAt i (fee L A i) x := by
    have := plus (put x i none); have := plus (put x i (some 0))
    have := plus (put x i (some 1)); have := plus (put x i (some 2))
    simp only [allAt,sum4,sum3]; omega
  have b : 9 * allAt i (fee L A i) x ≤
      (6+s) * (2*allAt i (fun v => occupied L v * fee L A i v) x) := by
    simpa only [allAt,sum4,sum3,N,Nat.mul_assoc,Nat.mul_add] using k
  rw [Nat.add_mul, Nat.mul_left_comm s 2] at b
  rw [Nat.add_mul, Nat.mul_assoc 2 s]
  omega

theorem pay_local (h : Double L) (A : Fin d → Prop) (f : Window d → Nat)
    (stab : ∀ i, A i → ∀ x, field L i x % 2 = 1 → ∀ u, f (put x i u) = f x) {s : Nat}
    (width : LocalBudget L A s) :
    9*subtotal (fun x => f x * active L A x) (emptyAt L) ≤
      (3+2*s)*subtotal (fun x => f x * active L A x) (occupied L) := by
  let R (g : Window d → Nat) (i : Fin d) (x : Window d) := f x * (g x * fee L A i x)
  have row (i : Fin d) (x) : 9 * allAt i (R (emptyAt L) i) x ≤
      (3+2*s) * allAt i (R (occupied L) i) x := by
    by_cases p : First L A i x
    · have l := Nat.mul_le_mul_left (f x) (line h width p)
      rw [Nat.mul_left_comm _ 9, Nat.mul_left_comm _ (3+2*s)] at l
      simpa only [R,allAt,sum4,sum3,stab i p.1 x p.2.1,Nat.mul_add] using l
    have no (u) : ¬First L A i (put x i u) := by
      intro hu
      apply p
      simpa only [put_twice,put_back] using preserve hu (axis x i)
    simp [R,allAt,sum4,sum3,fee,no]
  have per (i) : 9*census 1 1 (R (emptyAt L) i) ≤
      (3+2*s)*census 1 1 (R (occupied L) i) := by
    have q := census_mono 1 1 (row i)
    rw [census_mul,census_mul,average,average,Nat.mul_left_comm 9,Nat.mul_left_comm (3+2*s)] at q
    exact Nat.le_of_mul_le_mul_left q (by decide)
  have eq (g) : sumI (fun i => census 1 1 (R g i)) =
      scale d * subtotal (fun x => f x * active L A x) g := by
    rw [←census_sumI 1 1 (R g),subtotal,←census_mul]
    apply congrArg (census 1 1)
    funext x
    simp only [R,sumI_mul,fees]
    ac_rfl
  have q := sumI_mono per
  rw [sumI_mul,sumI_mul,eq,eq,Nat.mul_left_comm 9,Nat.mul_left_comm (3+2*s)] at q
  exact Nat.le_of_mul_le_mul_left q (scale_pos _)

theorem pay (h : Double L) (A : Fin d → Prop) (f : Window d → Nat)
    (stab : ∀ i, A i → ∀ x, field L i x % 2 = 1 → ∀ u, f (put x i u) = f x) {s : Nat}
    (width : ∀ i, A i → sumI (band L A i) ≤ s+1) :
    9*subtotal (fun x => f x * active L A x) (emptyAt L) ≤
      (3+2*s)*subtotal (fun x => f x * active L A x) (occupied L) :=
  pay_local h A f stab (local_of_width width)

end Ternary.Active.Refine.Cascade
