import Ternary.Chart

/-! Algebra of weighted window counts: changing a single coordinate,
    charging to children, and commuting the coordinate and box sums. -/
namespace Ternary.Chart
open Lower

variable {d : Nat} {α : Type}

theorem sumI_swap (L : List α) (f : Fin d → α → Nat) :
    sumI (fun i => total L (f i)) = total L (fun b => sumI (fun i => f i b)) := by
  induction L with
  | nil => simp [sumI_zero]
  | cons _ _ ih => simp only [total_cons, sumI_add, ih]

theorem sumI_ge (f : Fin d → Nat) (i : Fin d) : f i ≤ sumI f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sumI]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih (fun t => f t.succ) j) (Nat.le_add_left _ _)

theorem total_scale (L : List α) (f : α → Nat) (a : Nat) :
    total L (fun b => a*f b) = a*total L f := by
  induction L <;> simp_all [Nat.mul_add]

theorem total_const (L : List α) (a : Nat) : total L (fun _ => a) = a*L.length := by
  induction L <;> simp_all [Nat.mul_succ, Nat.add_comm]

theorem total_plus (L : List α) (f g : α → Nat) :
    total L (fun b => f b + g b) = total L f + total L g := by
  induction L <;> simp_all <;> omega

theorem total_le (L : List α) (f g : α → Nat) (h : ∀ b ∈ L, f b ≤ g b) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h b List.mem_cons_self)
      (ih fun v hv => h v (List.mem_cons_of_mem b hv))

private theorem putFront (x : Window (d+1)) (a : Cut) :
    put x 0 a = (a,x.2) := rfl
private theorem putTail (x : Window (d+1)) (a : Cut) (j : Fin d) :
    put x j.succ a = (x.1,put x.2 j a) := rfl

theorem child_axis (c : Window d) (i : Fin d) (v : Fin 3) :
    axis (child c i v) i = some v := by
  unfold child
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [axis, putFront, putTail, Fin.cases_zero, Fin.cases_succ, ih]

theorem undo_child (c : Window d) (i : Fin d) (v : Fin 3) (h : axis c i = none) :
    put (child c i v) i none = c := by
  unfold child
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i <;> intro h <;>
      simp only [axis, putFront, putTail, Fin.cases_zero, Fin.cases_succ] at h ⊢
    · rw [← h]; rfl
    · exact congrArg (fun y : Window n => (c.1,y)) (ih c.2 j h)

variable (P Q : Nat)

theorem census_sumI {n : Nat} (f : Fin n → Window d → Nat) :
    census P Q (fun c => sumI (fun i => f i c)) =
    sumI (fun i => census P Q (f i)) := by
  induction n with
  | zero => simp [sumI, census_const]
  | succ n ih =>
    rw [sumI]
    simp only [sumI, census_add]
    rw [ih (fun i => f i.succ)]

private theorem linear4 (a b c e A B C E : Nat) (ha : Q*a = P*A)
    (hb : Q*b = P*B) (hc : Q*c = P*C) (he : Q*e = P*E) :
    Q * (P*a + Q*(b+c+e)) = P * (P*A + Q*(B+C+E)) := by grind

/-- A parent of weight P is replaced by its three children of weight Q. -/
theorem transport (i : Fin d) (f : Window d → Nat) :
    Q * census P Q (fun c => if axis c i = none then sum3 (fun v => f (child c i v)) else 0) =
    P * census P Q (fun c => if axis c i = none then 0 else f c) := by
  unfold child
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [census, axis, Fin.cases_zero, sum3, Option.some_ne_none,
        ite_false, ite_true, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      rw [census_mul, census_mul]; ac_rfl
    · rw [census, census]
      simp only [axis, put, Fin.cases_succ, census_add, census_mul]
      have h := fun (u : Cut) => ih j (fun y => f (u, y))
      exact linear4 P Q _ _ _ _ _ _ _ _ (h none) (h (some 0)) (h (some 1)) (h (some 2))

/-- Compare functions by grouping each fibre into its star and three children. -/
theorem grouped (i : Fin d) (f g : Window d → Nat)
    (hs : ∀ c, axis c i = none → f c ≤ g c)
    (hc : ∀ c, axis c i = none →
      sum3 (fun v => f (child c i v)) ≤ sum3 (fun v => g (child c i v))) :
    census P Q f ≤ census P Q g := by
  unfold child at hc
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hs hc
    refine Fin.cases ?_ (fun j => ?_) i <;> intro hs hc <;> rw [census, census]
    · apply census_mono
      intro c
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hs (none,c) rfl))
        (Nat.mul_le_mul_left _ (hc (none,c) rfl))
    · have line (u : Cut) : census P Q (d := n) (fun y => f (u,y)) ≤
          census P Q (d := n) (fun y => g (u,y)) :=
        ih j _ _ (fun y hy => hs (u,y) hy) (fun y hy => hc (u,y) hy)
      simp only [census_add, census_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (line none))
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (line _) (line _)) (line _)))

theorem unit_cost (L : List (Box d)) (f : Box d → Nat) :
    census P Q (fun c => total (units L c) f) =
    total L (fun b => f b * ((2*Q)^pairs b * (P+Q)^(d-pairs b))) := by
  have v : ∀ {n : Nat} (c : Window n) (b : Box n), vol c b = 1 ↔ vol c b % 2 = 1 := by
    intro n c b
    induction n with
    | zero => simp [vol]
    | succ n ih =>
      rw [vol]
      rcases overlap_cases c.1 b.1 with h|h|h <;> rw [h]
      · simp
      · rw [Nat.one_mul]; exact ih c.2 b.2
      · omega
  have e (M : List (Box d)) (c : Window d) :
      total (units M c) f = total M (fun b => f b * (vol c b % 2)) := by
    induction M with
    | nil => rfl
    | cons b bs ih =>
      by_cases h : vol c b = 1
      · simp only [units, List.filter_cons, decide_eq_true_eq, h, ite_true, total_cons,
          Nat.mul_one, show 1 % 2 = 1 by rfl] at ih ⊢
        rw [ih]
      · have z : vol c b % 2 = 0 := by rw [v] at h; omega
        simp only [units, List.filter_cons, decide_eq_true_eq, h, ite_false, z, total_cons,
          Nat.mul_zero, Nat.zero_add] at ih ⊢
        exact ih
  simp only [e, census_total, census_mul, odd_box]

end Ternary.Chart
