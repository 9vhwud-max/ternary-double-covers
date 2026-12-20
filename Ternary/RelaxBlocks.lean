import Ternary.Relax

/-! The only signature information transported along a hole line is
whether at least two parts are active. Arrows may cross in either
direction, including within a single strongly connected component. -/
namespace Ternary.Active.Refine.Cascade.Relax
open Lower Chart Block
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n} {k : Fin n}
  {x : Window d} {K : Window d → Nat}

def Marked (L : List (Box d)) (c : Fin d → Fin n) :=
  Through L (fun x => manyOn (sig L c x))

def Whole (L : List (Box d)) (c : Fin d → Fin n) (k : Fin n) :=
  ∀ i, c i = k → ∀ x u, active L (rest c k) (put x i u) = active L (rest c k) x

theorem marked_of (loc : LocalBits L c) : Marked L c :=
  fun _ _ h _ u => congrArg manyOn (sig_move loc h u)

theorem whole_of (loc : LocalBits L c) (k : Fin n) : Whole L c k := by
  intro i a x u
  have q : Y L (rest c k) (put x i u) = Y L (rest c k) x := by
    rw [←away_off,←away_off]; unfold other; rw [away_move loc k i a]
  have := outside_odd (L:=L) (A:=rest c k) x
  have := outside_odd (L:=L) (A:=rest c k) (put x i u)
  omega

theorem stable (s : Through L K) (A : Fin d → Prop) : Outer.Stable L A K := by
  intro i x p u
  obtain ⟨v,e⟩ := p.2
  have eq := s i (put x i v) (by rw [field_self]; exact p.1.2.1) e
  have g := eq u
  have h := eq (axis x i)
  rw [put_twice] at g h
  rw [put_back] at h
  exact g.trans h.symm

theorem local_cost (cov : Double L) (w : Five L) (s : Through L K) :
    10 * census 1 1 K ≤ 11 * subtotal K (count L) := by
  apply Outer.local_five cov (Block.width w (fun _ => True)) K _ (stable s _)
  intro x _ z
  obtain ⟨i,_,o⟩ := starred cov z
  exact ⟨i,trivial,o⟩

private theorem two_at (p : manyOn (sig L c x) ≠ 0) (z : count L x = 0)
    (cov : Double L) : Two L x := by
  obtain ⟨i,_,o⟩ := starred cov z
  apply Classical.byContradiction; intro no
  have one (j : Fin n) : sig L c x j = if j=c i then 1 else 0 := by
    by_cases e : j=c i
    · rw [ite_eq_left e]; exact (sig_off _ _ _ _).mpr ⟨i,e.symm,o⟩
    have b : sig L c x j ≠ 1 := by
      intro h
      obtain ⟨a,f,r⟩ := (sig_off _ _ _ _).mp h
      exact no ⟨i,a,o,r,fun g => e (f.symm.trans (congrArg c g.symm))⟩
    have := sig_le L c x j
    rw [ite_eq_right e]; omega
  unfold manyOn Block.tally at p
  rw [funext one,sumI_delta] at p
  exact p (by decide)

theorem together (cov : Double L) (w : Five L) (s : Marked L c) :
    12 * V L c manyOn ≤ 11 * N L c manyOn := by
  have h := joint cov w s (fun _ p z => two_at p z cov)
  unfold V N; omega

private theorem on_axis (i : Fin d) (o : field L i x % 2 = 1) (k : Fin n) :
    one (sig L c x) = 1 - manyOn (sig L c x) ∧
    solo k (sig L c x) = if k=c i then 1 - manyOn (sig L c x) else 0 := by
  have a : sig L c x (c i) = 1 := (sig_off _ _ _ _).mpr ⟨i,rfl,o⟩
  have t : 1 ≤ Block.tally (sig L c x) := Nat.le_trans (Nat.le_of_eq a.symm)
    (sumI_ge (sig L c x) (c i))
  by_cases e : k=c i
  · subst k
    unfold one manyOn solo; rw [a]
    repeat' first | omega | split
  have l := sumI_ge (fun j => if j=k then 0 else sig L c x j) (c i)
  rw [ite_eq_right (Ne.symm e),a] at l
  change 1 ≤ away k (sig L c x) at l
  have := away_eq (sig L c x) k
  rw [ite_eq_right e]
  unfold one manyOn solo
  repeat' first | omega | split

theorem singles (s : Marked L c) (k : Fin n) :
    Through L (fun x => solo k (sig L c x)) ∧ Through L (fun x => residual k (sig L c x)) := by
  have eq (i x) (o : field L i x % 2 = 1) (z : count L x = 0) (u) :
      one (sig L c (put x i u)) = one (sig L c x) ∧
      solo k (sig L c (put x i u)) = solo k (sig L c x) := by
    have a := on_axis (c:=c) i o k
    have b := on_axis (c:=c) (x:=put x i u) (L:=L) i (by rw [field_self,o]) k
    have h : manyOn (sig L c (put x i u)) = manyOn (sig L c x) := s i x o z u
    rw [h] at b
    exact ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
  exact ⟨fun i x o z u => (eq i x o z u).2,fun i x o z u =>
    by simp only [residual,(eq i x o z u).1,(eq i x o z u).2]⟩

theorem narrow (cov : Double L) (s : Marked L c)
    (small : Outer.Width L (piece c k) 4) :
    V L c (solo k) ≤ N L c (solo k) := by
  apply Outer.local_four cov small _ _ (stable (singles s k).1 _)
  intro x a
  have z := sig_le L c x k
  change sig L c x k = 1
  unfold solo at a; split at a <;> omega

theorem whole_price (cov : Double L) (e : Whole L c k) (sz : size (rest c k) ≤ 7) :
    133 * V L c (other k) ≤ 128 * N L c (other k) := by
  have a (x) : other k (sig L c x) = Y L (rest c k) x := away_off L c x k
  unfold V N; rw [funext a]
  exact seven_cost cov sz (fun i b => e i (Classical.byContradiction b))

theorem whole_five (cov : Double L) (e : Whole L c k) (sz : size (rest c k) = 5) :
    39 * V L c (other k) ≤ 32 * N L c (other k) := by
  apply whole_cost cov (fun _ => Modular.five) sz
  · exact fun x => Nat.le_of_eq (away_off L c x k)
  intro i b x u
  rw [away_off,away_off,Y,Y,e i (Classical.byContradiction b) x u]

end Ternary.Active.Refine.Cascade.Relax
