import Ternary.HighFinal
/-! Amortize transverse rows using every pure line with unused price
at most three. These need not have degree pattern (3,4,4). -/
namespace Ternary.Active.Refine.Foot.Offset.Grow
open Chart Lower Corner Cascade Toll Toll.Contact RG High
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

def Strong (L : List (Box d)) (j : Fin d) (x : Window d) :=
  pure L j x ∧ spare L x < 4

noncomputable def peg (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if K x ≠ 0 ∧ Strong L j x then 1 else 0

noncomputable def used (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if axis x j = none then 0 else peg L K j (put x j none)

noncomputable def hits (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  sumI (fun j => used L K j x)

noncomputable def peaks (L : List (Box d)) (K : Window d → Nat) :=
  sumI (fun j => census 1 1 (peg L K j))

theorem cert (s : Island L K a i) (e : used L K j x ≠ 0) :
    K x = 1 ∧ serves L j x ∧ Strong L j (put x j none) ∧ axis x j ≠ none ∧
    count L x = 2 ∧ used L K j x = 1 := by
  unfold used at e
  split at e
  · contradiction
  next letter =>
    unfold peg at e
    split at e
    · next p =>
      obtain ⟨n,t⟩ := p
      have g : serves L j x := by simpa only [put_twice,put_back] using keep t.1.1.1 (axis x j)
      rw [s.closed x j g none] at n
      refine ⟨by have := s.binary x; omega,g,t,letter,?_,?_⟩
      · cases eq : axis x j with
        | none => contradiction
        | some u =>
          have z := pos_of_pure t.1 u
          rw [put_twice,←eq,put_back] at z; exact z
      simp [used,letter,peg,t,s.closed x j g,n]
    contradiction

theorem least (w : Five L) (s : Island L K a i) (e : used L K j x ≠ 0) :
    3 ≤ crowd L x := by
  obtain ⟨_,g,p,o,_⟩ := cert s e
  have a := pure_receipts w p.1
  have b := (pure_of_small p.1.1.2.1 p.1.1.1 (Nat.lt_trans p.2 (by decide))).2
  have t := p.2
  simp only [sum3,put_twice] at a
  have lower (v : Fin 3) : 12 ≤ pay L j (put x j (some v)) := by
    have := Refine.price (Refine.weight w (keep g (some v))); omega
  have := lower 0; have := lower 1; have := lower 2
  have f := Refine.price (Refine.weight w g)
  cases he : axis x j with
  | none => contradiction
  | some u =>
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
      rw [←he,put_back] at a <;> omega

theorem active_rel (s : Island L K a i) (e : used L K j x ≠ 0) :
    rank L j = rank L i ∧ component L i j = 1 := by
  obtain ⟨n,g,_⟩ := cert s e
  have r := (fixed_outside s.direction (s.connected x (by omega))).2 j g
  exact ⟨r,ite_eq_left (same_component r.symm)⟩

theorem weight (s : Island L K a i) (x) :
    hits L K x ≤ K x * occupied L x * crowd L x := by
  unfold hits crowd
  rw [←sumI_mul]
  apply sumI_mono; intro j
  by_cases e : used L K j x=0
  · simp [e]
  obtain ⟨n,g,_,_,z,b⟩ := cert s e
  simp [b,n,occupied,z,vote,g]

theorem tally (L : List (Box d)) (K : Window d → Nat) :
    census 1 1 (hits L K) = 3*peaks L K := by
  have row (j : Fin d) (x : Window d) :
      allAt j (used L K j) x = 3*allAt j (peg L K j) x := by
    have z (u : Fin 3) : peg L K j (put x j (some u)) = 0 := by
      refine ite_eq_right (fun h => ?_)
      have := h.2.1.2.1
      rw [axis_put_self] at this; contradiction
    simp [allAt,sum4,sum3,used,z,axis_put_self,put_twice]
    omega
  have e (j) : census 1 1 (used L K j) = 3*census 1 1 (peg L K j) := by
    have t := congrArg (census 1 1) (funext (row j))
    rw [average,census_mul,average] at t; omega
  have t := congrArg sumI (funext e)
  rw [←census_sumI 1 1 (used L K),sumI_mul] at t
  exact t

end Ternary.Active.Refine.Foot.Offset.Grow
