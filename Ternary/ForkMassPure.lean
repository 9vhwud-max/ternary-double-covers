import Ternary.ForkMassTriple
import Ternary.ForkExampleRows

/-! A pure strained line survives simultaneous deletion as a blocked
ticket. Thus the productive-star estimate can feed the crossing test. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d} {i : Fin d}

private theorem full (a b c : Cut) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : a ≠ none) (nb : b ≠ none) (nc : c ≠ none) (u : Fin 3) :
    some u = a ∨ some u = b ∨ some u = c := by
  cases a <;> cases b <;> cases c <;> try contradiction
  simp only [ne_eq,Option.some.injEq] at *; omega

private theorem bright (s : pure L i x) (v : Fin 3) : 2 ≤ crowd L (put x i (some v)) := by
  obtain ⟨_,a,b,c,nd,_,ha,hb,hc,_,p⟩ := s.1.2.2.2.2
  have z : count L (put x i none) = 0 := by rw [←s.2.1,put_back,s.1.2.1]
  change count L (put x i a) = 2 at ha
  change count L (put x i b) = 2 at hb
  change count L (put x i c) = 2 at hc
  have na : a ≠ none := fun e => by subst a; omega
  have nb : b ≠ none := fun e => by subst b; omega
  have nc : c ≠ none := fun e => by subst c; omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  rcases full a b c nd.2.1.1 nd.2.1.2.1 nd.2.2.1.1 na nb nc v with e|e|e <;>
    rw [e] <;> unfold pattern at p <;> dsimp only at p <;> omega

theorem pure_witness (five : Five L) (s : pure L i x) : Witness L i x := by
  let Q (r : Nat) (j) := rank L j = r ∧ (rank L i = r → j=i)
  have possible (j) : ∃ k, Q (rank L j) k := by
    by_cases a : rank L i = rank L j
    · exact ⟨i,a,fun _ => rfl⟩
    exact ⟨j,rfl,fun h => (a h).elim⟩
  let g (j) := Classical.choose (possible j)
  have q (j) : Q (rank L j) (g j) := Classical.choose_spec (possible j)
  have same (j k) (a : rank L j = rank L k) : g j = g k := by
    have h (r t : Nat) (p : ∃ j, Q r j) (v : ∃ j, Q t j)
        (b : r=t) : Classical.choose p = Classical.choose v := by subst t; rfl
    exact h _ _ _ _ a
  let A (j) := sumI (component L j) ≤ 4 ∨ j ≠ g j
  have c : Cut41 L A := trim five (omitAt:=g) (fun j => (q j).1) same
  have o : ¬ A i := by
    have h := competitors x s.1.1
    rw [s.1.2.2.2.1] at h
    unfold A; rw [(q i).2 rfl]; omega
  have row (u) : put x i u = x ∨
      (count L (put x i u) = 2 ∧ ∃ j, Live L A j (put x i u)) := by
    cases u with
    | none => exact .inl (by rw [← s.2.1,put_back])
    | some v =>
      refine .inr ⟨Corner.pos_of_pure s v,?_⟩
      let y := put x i (some v)
      apply Classical.byContradiction
      intro no
      have e (j) : vote L y j ≤ (if j=i then 1 else 0) := by
        by_cases t : serves L j y
        · have ij := keep s.1.1 (some v)
          have a : rank L i = rank L j :=
            Nat.le_antisymm (ij.1.2 j t.1.1) (t.1.2 i ij.1.1)
          by_cases eq : j=i
          · rw [vote,ite_eq_left t,ite_eq_left eq]; exact Nat.le_refl _
          have m : A j := .inr (by rw [(q j).2 a]; exact eq)
          exact False.elim (no ⟨j,⟨m,t.1.1,fun k _ => t.1.2 k⟩,t.2⟩)
        simp [vote,t]
      have k := sumI_mono e
      rw [sumI_delta] at k
      exact (by decide : ¬ (2:Nat) ≤ 1) (Nat.le_trans (bright s v) k)
  obtain ⟨p,_,r⟩ := Example.zero_ticket o s.1.2.1 s.1.1.1.1 s.2.2 row
  exact ⟨A,c,by omega,p⟩

theorem pure_mass (cov : Double L) (five : Five L) :
    54 * 4^d + 7 * census 1 1 (single L) ≤
    54 * (2^d * L.length) + 9 * census 1 1 (marked L) := by
  have e (y) (j) : pureFlag L j y ≤ flag L j y := by
    by_cases p : pure L j y
    · simp [pureFlag,flag,p,pure_witness five p]
    simp [pureFlag,p]
  have q := census_mono 1 1 (fun y => sumI_mono (e y))
  rw [census_sumI 1 1 (flag L),show sumI (fun i => census 1 1 (flag L i)) =
      census 1 1 (marked L) from distinct_rows L] at q
  change pureCount L ≤ _ at q
  have := star_bound cov five; omega

theorem pure_cross (cov : Double L) (five : Five L) :
    540 * 4^d + 70 * census 1 1 (single L) + 9 * census 1 1 (gap L) ≤
    540 * (2^d * L.length) + 108 * census 1 1 (lit L) := by
  have := pure_mass cov five
  have := pay cov five
  omega

end Ternary.Active.Refine.Cascade.ForkCount
