import Ternary.HubTightEnd
/-! Marked lines: extend the ordinary-row method to include pattern 334. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG High
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

def Marked (L : List (Box d)) (j : Fin d) (x : Window d) :=
  pure L j x ∧ spare L x < 7

noncomputable def peg (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if K x ≠ 0 ∧ Marked L j x then 1 else 0

noncomputable def used (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if axis x j = none then 0 else peg L K j (put x j none)

noncomputable def hits (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  sumI (fun j => used L K j x)

noncomputable def peaks (L : List (Box d)) (K : Window d → Nat) :=
  sumI (fun j => census 1 1 (peg L K j))

theorem cert (s : Island L K a i) (e : used L K j x ≠ 0) :
    K x = 1 ∧ serves L j x ∧ Marked L j (put x j none) ∧ axis x j ≠ none ∧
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

private theorem test : ∀ a b c : Fin 5,
    let p := a.val+1
    let q := b.val+1
    let r := c.val+1
    p+q+r ≤ 11 → 60/p+60/q+60/r ≤ 56 → 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r := by decide

theorem least (w : Five L) (s : Island L K a i) (e : used L K j x ≠ 0) :
    3 ≤ crowd L x := by
  obtain ⟨_,g,p,o,_⟩ := cert s e
  have a := pure_receipts w p.1
  have b := (pure_of_small p.1.1.2.1 p.1.1.1 (Nat.lt_trans p.2 (by decide))).2
  have t := p.2
  have c := Refine.pressure _ p.1.1.1 p.1.1.2.1
  rw [allAt,sum4,p.1.1.2.2.1,p.1.1.2.2.2.1,put_twice,p.1.1.2.2.1] at c
  have u := Refine.weight w (keep g (some 0))
  have v := Refine.weight w (keep g (some 1))
  have r := Refine.weight w (keep g (some 2))
  simp only [sum3,put_twice,u.1,v.1,r.1] at a c
  have m := test ⟨crowd L (put x j (some 0))-1,by omega⟩
    ⟨crowd L (put x j (some 1))-1,by omega⟩ ⟨crowd L (put x j (some 2))-1,by omega⟩
  simp only [Nat.sub_add_cancel u.2.1,Nat.sub_add_cancel v.2.1,Nat.sub_add_cancel r.2.1] at m
  have f := m (by omega) (by omega)
  cases he : axis x j with
  | none => contradiction
  | some u =>
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
      rw [←he,put_back] at f <;> omega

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

end Ternary.Active.Refine.Foot.Offset.RingTight
