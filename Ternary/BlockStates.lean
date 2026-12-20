import Ternary.CrossJoint
import Ternary.SoloArith

/-! The activity signature records just one bit per part. Changes
within a part need not be independent of the other parts. -/
namespace Ternary.Active.Refine.Cascade.Block
open Lower Chart Outer
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n} {i : Fin d} {x : Window d}

def piece (c : Fin d → Fin n) (k : Fin n) (i : Fin d) := c i = k
def rest (c : Fin d → Fin n) (k : Fin n) (i : Fin d) := c i ≠ k

noncomputable section
def sig (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) (k : Fin n) :=
  active L (piece c k) x

def LocalBits (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ k i, c i ≠ k → ∀ x u, sig L c (put x i u) k = sig L c x k

def Split (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ i j, changes L i j → c i = c j

def tally (f : Fin n → Nat) := sumI f
def idle (f : Fin n → Nat) := if tally f = 0 then 1 else 0
def one (f : Fin n → Nat) := if tally f = 1 then 1 else 0
def manyOn (f : Fin n → Nat) := if 2 ≤ tally f then 1 else 0
def solo (k : Fin n) (f : Fin n → Nat) := if tally f = 1 then f k else 0
def inc (k : Fin n) (f : Fin n → Nat) := if tally f = 2 then f k else 0
def away (k : Fin n) (f : Fin n → Nat) := sumI (fun j => if j = k then 0 else f j)
def other (k : Fin n) (f : Fin n → Nat) := if away k f = 0 then 1 else 0
def residual (k : Fin n) (f : Fin n → Nat) := one f - solo k f

def V (L : List (Box d)) (c : Fin d → Fin n) (m : (Fin n → Nat) → Nat) :=
  census 1 1 (fun x => m (sig L c x))

def N (L : List (Box d)) (c : Fin d → Fin n) (m : (Fin n → Nat) → Nat) :=
  subtotal (fun x => m (sig L c x)) (count L)

theorem sig_le (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) (k : Fin n) :
    sig L c x k ≤ 1 := Nat.le.intro (outside_odd (L:=L) (A:=piece c k) x)

theorem sig_off (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) (k : Fin n) :
    sig L c x k = 1 ↔ ∃ i, c i = k ∧ field L i x % 2 = 1 := by
  unfold sig active piece; split <;> simp_all

theorem sig_move (loc : LocalBits L c) (e : field L i x % 2 = 1) (u : Cut) :
    sig L c (put x i u) = sig L c x := by
  funext k
  by_cases a : c i = k
  · exact ((sig_off _ _ _ _).mpr ⟨i,a,by rw [field_self]; exact e⟩).trans
      ((sig_off _ _ _ _).mpr ⟨i,a,e⟩).symm
  exact loc k i a x u

theorem away_eq (f : Fin n → Nat) (k : Fin n) : away k f + f k = tally f := by
  have e (j : Fin n) : (if j=k then 0 else f j) + f k * (if j=k then 1 else 0) = f j := by
    by_cases z : j=k <;> simp [z]
  have a := congrArg sumI (funext e)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at a
  exact a

theorem away_move (loc : LocalBits L c) (k : Fin n) (i) (e : c i=k) (x : Window d) (u) :
    away k (sig L c (put x i u)) = away k (sig L c x) := by
  unfold away; apply congrArg sumI; funext j
  by_cases a : j=k
  · simp [a]
  rw [loc j i (fun p => a (p.symm.trans e))]

theorem away_off (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) (k : Fin n) :
    other k (sig L c x) = Y L (rest c k) x := by
  have eq : away k (sig L c x) = 0 ↔ Y L (rest c k) x = 1 := by
    rw [Y_eq]
    constructor
    · rintro a ⟨i,m,o⟩
      have b := sumI_ge (fun j => if j=k then 0 else sig L c x j) (c i)
      rw [ite_eq_right (show c i ≠ k from m),(sig_off _ _ _ _).mpr ⟨i,rfl,o⟩] at b
      exact Nat.not_le_of_lt (show away k (sig L c x) < 1 by omega) b
    intro q
    have z (j : Fin n) : (if j=k then 0 else sig L c x j) = 0 := by
      by_cases a : j=k
      · simp [a]
      rw [ite_eq_right a]
      have v : sig L c x j ≠ 1 := by
        intro b
        obtain ⟨i,p,t⟩ := (sig_off _ _ _ _).mp b
        exact q ⟨i,fun h => a (p.symm.trans h),t⟩
      have := sig_le L c x j; omega
    unfold away; rw [funext z,sumI_zero]
  have := outside_odd (L:=L) (A:=rest c k) x
  unfold other; split <;> omega

theorem states (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) (k : Fin n) :
    idle (sig L c x) + solo k (sig L c x) = other k (sig L c x) ∧
    solo k (sig L c x) + residual k (sig L c x) = one (sig L c x) ∧
    other k (sig L c x) + residual k (sig L c x) + manyOn (sig L c x) = 1 := by
  have := sig_le L c x k
  have := away_eq (sig L c x) k
  unfold idle solo other residual manyOn one solo
  repeat' first | omega | split

theorem pair_rate (loc : LocalBits L c) (k : Fin n) :
    V L c (solo k) * (V L c one - V L c (solo k)) = V L c idle * V L c (inc k) := by
  let f (x) := sig L c x k
  let g (x) := away k (sig L c x)
  let q (x) := 1 - f x
  let a (x) := if g x = 0 then 1 else 0
  let b (x) := if g x = 1 then 1 else 0
  have fp : ∀ i, ¬piece c k i → ∀ x u, f (put x i u) = f x := loc k
  have qp : ∀ i, ¬piece c k i → ∀ x u, q (put x i u) = q x :=
    fun i e x u => congrArg (fun t => 1-t) (fp i e x u)
  have ap : ∀ i, piece c k i → ∀ x u, a (put x i u) = a x :=
    fun i e x u => congrArg (fun t => if t=0 then 1 else 0) (away_move loc k i e x u)
  have bp : ∀ i, piece c k i → ∀ x u, b (put x i u) = b x :=
    fun i e x u => congrArg (fun t => if t=1 then 1 else 0) (away_move loc k i e x u)
  have key (x) : solo k (sig L c x) = f x * a x ∧ idle (sig L c x) = q x * a x ∧
      inc k (sig L c x) = f x * b x ∧ one (sig L c x) = f x * a x + q x * b x := by
    have t : g x + f x = tally (sig L c x) := away_eq _ _
    have u : f x ≤ 1 := sig_le _ _ _ _
    unfold solo idle inc one
    change (if tally (sig L c x) = 1 then f x else 0) = _ ∧ _ ∧
      (if tally (sig L c x) = 2 then f x else 0) = _ ∧ _
    unfold a b q; repeat' first | omega | split
  unfold V
  rw [funext (fun x => (key x).1),funext (fun x => (key x).2.1),
    funext (fun x => (key x).2.2.1),funext (fun x => (key x).2.2.2),census_add,
    Nat.add_sub_cancel_left]
  change subtotal f a * subtotal q b = subtotal q a * subtotal f b
  have pos := Nat.pow_pos (n:=d) (show 0<4 by decide)
  apply Nat.eq_of_mul_eq_mul_left pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [←Nat.mul_assoc,←Nat.mul_assoc (4^d),Nat.mul_mul_mul_comm (4^d) (4^d),
    Nat.mul_mul_mul_comm (4^d) (4^d),independent fp ap,independent qp bp,
    independent qp ap,independent fp bp]
  ac_rfl

theorem pivotal (loc : LocalBits L c) (pos : 0 < n) :
    ∃ k, 4*V L c (residual k) ≤ 8*V L c idle + V L c manyOn := by
  let S (i) := V L c (solo i)
  let W (i) := V L c (inc i)
  have s : sumI S = V L c one := by
    unfold S V
    rw [←census_sumI 1 1 (fun i x => solo i (sig L c x))]
    apply congrArg (census 1 1); funext x
    unfold solo one; split
    · next e => exact e
    exact sumI_zero _
  have w : sumI W ≤ 2 * V L c manyOn := by
    unfold W V
    rw [←census_sumI 1 1 (fun i x => inc i (sig L c x)),←census_mul]
    apply census_mono
    intro x
    unfold inc manyOn
    by_cases q : tally (sig L c x) = 2
    · simp only [q,ite_true, Nat.le_refl,Nat.mul_one]; exact Nat.le_of_eq q
    simp only [ite_eq_right q,sumI_zero,Nat.zero_le]
  obtain ⟨k,b⟩ := top_solo (I:=V L c idle) pos S W
    (fun i => by rw [s]; exact Nat.le_of_eq (pair_rate loc i)) w
  have a : S k + V L c (residual k) = V L c one := by
    unfold S V; rw [←census_add,funext (fun x => (states L c x k).2.1)]
  rw [s] at b; exact ⟨k,by omega⟩

end
end Ternary.Active.Refine.Cascade.Block
