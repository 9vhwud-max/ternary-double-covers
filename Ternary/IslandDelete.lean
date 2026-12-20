import Ternary.ThinMask

/-! Delete one direction of a productive island. Every unit of its true
deficit then needs a hole whose unique odd axis in the component was
the deleted one. The exterior carry is constant on a terminal island. -/
namespace Ternary.Active.Refine.Cascade
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {a x : Window d}
  {i j : Fin d}

def Lone (L : List (Box d)) (i j : Fin d) (x : Window d) :=
  count L x = 0 ∧ field L j x % 2 = 1 ∧
    ∀ k, rank L k = rank L i → field L k x % 2 = 1 → k = j

noncomputable def loneAt (L : List (Box d)) (i j : Fin d) (x : Window d) :=
  if Lone L i j x then 1 else 0

def exceptAxis (L : List (Box d)) (i j k : Fin d) :=
  rank L k = rank L i ∧ k ≠ j

private theorem along (p : Path L i j) : rank L i ≤ rank L j := by
  induction p with
  | nil => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (ordered _ _ e)

private theorem visible (s : Island L K a i) (m : K x ≠ 0) :
    ∃ k, serves L k x ∧ rank L k = rank L i := by
  have p := s.connected x m
  have e : ∃ k, serves L k x := by
    cases p with
    | here => exact ⟨i,s.direction⟩
    | step _ h v => exact ⟨_,keep h v⟩
  obtain ⟨k,q⟩ := e
  exact ⟨k,q,(fixed_outside s.direction p).2 k q⟩

private theorem retained (s : Island L K a i) :
    Outer.Stable L (exceptAxis L i j) K := by
  have fix {x k} (p : Outer.Live L (exceptAxis L i j) k x) (m : K x ≠ 0) :
      ∀ u, K (put x k u) = K x := by
    obtain ⟨l,q,r⟩ := visible s m
    have h : serves L k x := ⟨⟨p.1.2.1,fun t f => by
      rw [p.1.1.1,←r]; exact q.1.2 t f⟩,p.2⟩
    exact s.closed x k h
  intro k x p u
  by_cases m : K x = 0
  · by_cases n : K (put x k u) = 0
    · exact n.trans m.symm
    have g := fix (Outer.moved p u) n (axis x k)
    rw [put_twice,put_back] at g
    exact g.symm
  exact fix p m u

private theorem narrow (five : Five L) (e : rank L j = rank L i) :
    ∀ k, exceptAxis L i j k → sumI (band L (exceptAxis L i j) k) ≤ 4 := by
  intro k p
  have row (l) : band L (exceptAxis L i j) k l + (if l=j then 1 else 0) ≤ component L k l := by
    by_cases lj : l=j
    · subst l
      have m := same_component (p.1.trans e.symm)
      simp [band,exceptAxis,component,m]
    simp [band,lj]
    split <;> omega
  have t := sumI_mono row
  rw [sumI_add,sumI_delta] at t
  have := five k; omega

/-- The bonus on surviving directions is also covered by the same
single-direction holes. No minimality or terminal hypothesis. -/
theorem deletion_balance (cov : Double L) (five : Five L) (s : Island L K a i)
    (same : Path L i j ∧ Path L j i) :
    60*census 1 1 K + subtotal K (Outer.bonus L (exceptAxis L i j)) ≤
      60*subtotal K (count L) + 60*subtotal K (loneAt L i j) := by
  let A := exceptAxis L i j
  have e := Nat.le_antisymm (along same.2) (along same.1)
  have key := Outer.four_balance cov (narrow five e) K (retained s)
  have row (x) : K x + K x * active L A x * count L x ≤
      K x * active L A x + K x * count L x + K x * loneAt L i j x := by
    by_cases odd : ∃ k, A k ∧ field L k x % 2 = 1
    · simp [active,odd]
    rw [show active L A x = 0 from ite_eq_right odd]
    by_cases m : K x = 0
    · simp [m]
    by_cases z : count L x = 0
    · obtain ⟨k,q,r⟩ := visible s m
      have only (l) (a : rank L l = rank L i) (g : field L l x % 2 = 1) : l=j :=
        Classical.byContradiction fun n => odd ⟨l,⟨a,n⟩,g⟩
      have p : Lone L i j x := ⟨z,(only k r q.1.1) ▸ q.1.1,only⟩
      simp [loneAt,p]
    have := Nat.mul_le_mul_left (K x) (show 1 ≤ count L x by omega)
    omega
  have t := census_mono 1 1 row
  rw [census_add,census_add,census_add] at t
  unfold A at t
  unfold subtotal at key ⊢
  dsimp only at key
  omega

theorem deletion (cov : Double L) (five : Five L) (s : Island L K a i)
    (same : Path L i j ∧ Path L j i) :
    census 1 1 K - subtotal K (count L) ≤ subtotal K (loneAt L i j) := by
  have := deletion_balance cov five s same; omega

def TerminalRank (L : List (Box d)) (i : Fin d) :=
  ∀ k l, rank L k = rank L i → rank L l ≠ rank L i → ¬changes L k l

noncomputable def outerTerm (L : List (Box d)) (i : Fin d) (x : Window d) (k : Fin d) :=
  if rank L k = rank L i then 0 else term L x k

noncomputable def outerCarry (L : List (Box d)) (i : Fin d) (x : Window d) :=
  sumI (outerTerm L i x) % 2

theorem terminal_carry (s : Island L K a i) (t : TerminalRank L i) (m : K x ≠ 0) :
    outerCarry L i x = outerCarry L i a := by
  have p := s.connected x m
  clear m
  induction p with
  | here => rfl
  | @step c k p h v ih =>
    have e := (fixed_outside s.direction p).2 k h
    refine Eq.trans ?_ ih
    apply mod_sum
    intro l
    by_cases f : rank L l = rank L i
    · simp [outerTerm,f]
    have ne : k ≠ l := fun w => f (w ▸ e)
    simp only [outerTerm,ite_eq_right f,term,axis_put_other _ _ _ _ ne]
    split
    · exact Classical.byContradiction fun no => t k l e f ⟨c,v,h.1.1,no⟩
    rfl

theorem lone_star (cov : Double L) (s : Island L K a i) (t : TerminalRank L i)
    (same : Path L i j ∧ Path L j i) (m : K x ≠ 0) (p : Lone L i j x) :
    axis x j = none ↔ outerCarry L i a = 0 := by
  have e := Nat.le_antisymm (along same.2) (along same.1)
  let bit := if axis x j = none then 1 else 0
  have row (k) : term L x k % 2 =
      (outerTerm L i x k + bit * (if k=j then 1 else 0)) % 2 := by
    by_cases kj : k=j
    · subst k; simp [outerTerm,e,term,bit]; split <;> simp [p.2.1]
    by_cases f : rank L k = rank L i
    · have no : field L k x % 2 ≠ 1 := fun g => kj (p.2.2 k f g)
      simp [outerTerm,kj,f,term]; split <;> omega
    simp [outerTerm,kj,f]
  have u := mod_sum row
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at u
  have c : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  rw [p.1,carry,u] at c
  rw [←terminal_carry s t m]
  unfold outerCarry
  unfold bit at c
  by_cases z : axis x j = none
  · rw [ite_eq_left z] at c; exact iff_of_true z (by omega)
  rw [ite_eq_right z] at c; exact iff_of_false z (by omega)

end Ternary.Active.Refine.Cascade
