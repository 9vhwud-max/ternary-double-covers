import Ternary.HubBoxSides

/-! Tournament score constraint and the parity obstruction on five 245 lines. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open RG Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

theorem regular {K : Window d → Nat} {a : Window d} (cov : Double L)
    (s : Island L K a i) (m : subtotal K (multiple L) = 0) (b0 : subtotal K (lateHole L) = 0)
    (n : K x ≠ 0) (b : Box d) : Regular L x b := by
  intro j h k p
  obtain ⟨u,z⟩ := p.2
  have v : K (put (flip b x j) k u) ≠ 0 := by
    rw [s.closed _ _ p];unfold Chart.flip
    rw [s.closed _ _ (step_gold h).1];exact n
  have eq := High.star cov s m b0 v z (keep p u)
  rw [axis_put_self] at eq
  exact ⟨p,eq ▸ z⟩

theorem tournament (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (ne : i ≠ j) :
    vote L (flip b x i) j + vote L (flip b x j) i = 1 := by
  have ae := alternate cov w p n rb rc hi j
  have be := alternate cov w p n rb rc hj i
  simp only [g,hi,hj,ne,Ne.symm ne,ite_true,ite_false] at ae be
  have atMost {b c : Box d} (ct : Centre L x b c) (r : Regular L x b) (q : Quiet L x c) :
      vote L (flip b x i) j + vote L (flip b x j) i ≤ 1 := by
    by_cases a : serves L j (flip b x i)
    · have no : ¬serves L i (flip b x j) := by
        intro m
        have := crossing cov ct hi hj ne (r i hi j a) (r j hj i m)
        have := q i j hi hj ne
        omega
      simp [vote,a,no]
    simp [vote,a];split <;> omega
  have := atMost p rb qc
  have := atMost p.swap rc qb
  omega

private theorem transpose {n : Nat} (f : Fin d → Fin n → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction d with
  | zero => simp only [sumI,sumI_zero]
  | succ d ih =>
    change sumI (f 0) + sumI (fun i : Fin d => sumI (f i.succ)) =
      sumI (fun j => f 0 j + sumI (fun i : Fin d => f i.succ j))
    rw [sumI_add,ih (fun i => f i.succ)]

theorem score (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) :
    sumI (fun i => g L x i * crowd L (flip b x i)) = 15 := by
  let A := fun i j => g L x i * vote L (flip b x i) j
  have pair (i j) : A i j + A j i = g L x i * (g L x j + (if j=i then 1 else 0)) := by
    by_cases hi : Gold L i x
    · by_cases hj : Gold L j x
      · by_cases ne : i=j
        · subst j
          have h : serves L i (flip b x i) := keep (step_gold hi).1 _
          simp [A,g,vote,h,hi]
        simpa [A,g,hi,hj,Ne.symm ne] using tournament cov w p n rb rc qb qc hi hj ne
      have no : ¬serves L j (flip b x i) := fun e => hj (saturated w n hi e)
      have neq : j ≠ i := by intro r;subst j;contradiction
      simp [A,g,hi,hj,vote,no,neq]
    by_cases hj : Gold L j x
    · have no : ¬serves L i (flip b x j) := fun e => hi (saturated w n hj e)
      simp [A,g,hi,hj,vote,no]
    simp [A,g,hi,hj]
  have row (i) : sumI (A i) + sumI (fun j => A j i) = 6 * g L x i := by
    rw [←sumI_add]
    simp only [pair,sumI_mul,sumI_add,sumI_delta,show sumI (g L x) = 5 from n]
    omega
  have rows := congrArg sumI (funext row)
  rw [sumI_add,←transpose A,sumI_mul,show sumI (g L x) = 5 from n] at rows
  simp only [A,sumI_mul] at rows
  unfold crowd
  omega

noncomputable def balanced (L : List (Box d)) (x : Window d) (b : Box d) :=
  sumI (fun i => if Gold L i x ∧ crowd L (flip b x i) = 3 then 1 else 0)

theorem odd (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) :
    balanced L x b % 2 = 1 := by
  let f := fun i => if Gold L i x ∧ crowd L (flip b x i) = 3 then 1 else 0
  let z := fun i => g L x i * crowd L (flip b x i)
  have k (i) : f i + 2 * (z i / 2) = z i := by
    by_cases h : Gold L i x
    · have := (profile cov p h (five w n)).2
      simp [f,z,g,h];split <;> omega
    simp [f,z,g,h]
  have t := congrArg sumI (funext k)
  rw [sumI_add,sumI_mul,show sumI z = 15 from score cov w p n rb rc qb qc] at t
  change sumI f % 2 = 1; omega

theorem dilemma (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c) :
    (∃ i, Gold L i x ∧ crowd L (flip b x i) = 3 ∧ crowd L (flip c x i) = 3) ∨
    ∃ i j, Gold L i x ∧ Gold L j x ∧ i ≠ j ∧
      (4 ≤ count L (flip b (flip b x i) j) ∨ 4 ≤ count L (flip c (flip c x i) j)) := by
  apply Classical.byContradiction;intro no
  have even (y : Window d) : count L y ≤ 2 ∨ 4 ≤ count L y := by
    have : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
    omega
  have qb : Quiet L x b := by
    intro i j a e ne
    exact (even _).resolve_right fun k => no (.inr ⟨i,j,a,e,ne,.inl k⟩)
  have qc : Quiet L x c := by
    intro i j a e ne
    exact (even _).resolve_right fun k => no (.inr ⟨i,j,a,e,ne,.inr k⟩)
  have nn (i) : ¬(Gold L i x ∧ crowd L (flip b x i) = 3) := by
    rintro ⟨r,t⟩
    have := (profile cov p r (five w n)).1
    exact no (.inl ⟨i,r,t,by omega⟩)
  have := odd cov w p n rb rc qb qc
  simp [balanced,nn,sumI_zero] at this

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
