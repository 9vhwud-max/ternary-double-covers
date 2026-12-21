import Ternary.OrbitLine

/-! The directed requests are allowed to cross all component boundaries. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b : Box d}
  {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}

def Request (L : List (Box d)) (i : Fin d) (x : Window d) :=
  Hot L x ∧ bit L x i ≠ 0

structure Legal (L B : List (Box d)) (A : Box d → Fin d → Window d → Nat) : Prop where
  unit : ∀ b i x, A b i x ≤ 1
  valid : ∀ b i x, A b i x ≠ 0 → Request L i x ∧ b ∈ carriers L i x ∧ oddHit x b = 0

structure Routed (L B : List (Box d)) (A : Box d → Fin d → Window d → Nat)
    : Prop extends Legal L B A where
  full : ∀ i x, Request L i x → ∃ b ∈ B, A b i x = 1

theorem exists_route (cov : Double L) : ∃ A, Routed L L A := by
  refine ⟨fun b i x => if Request L i x ∧ b ∈ carriers L i x ∧ oddHit x b = 0 then 1 else 0,
    ⟨fun b i x => ?_, fun b i x h => ?_⟩, fun i x e => ?_⟩
  · split <;> omega
  · split at h
    · assumption
    contradiction
  obtain ⟨b,a,q⟩ := Free.third (i:=i) (x:=x) cov (cert e.2).1
  exact ⟨b,(List.mem_filter.mp a).1,ite_eq_left ⟨e,a,q⟩⟩

noncomputable def active (A : Box d → Fin d → Window d → Nat) (b : Box d) (j : Fin d) :=
  if ∃ x, A b j x ≠ 0 then 1 else 0

noncomputable def span (A : Box d → Fin d → Window d → Nat) (b : Box d) :=
  sumI (active A b)

def paths (A : Box d → Fin d → Window d → Nat) (b : Box d) (x : Window d) :=
  sumI (fun i => allAt i (A b i) x)

theorem span_bound (r : Legal L B A) (b : Box d) : span A b ≤ pairs b := by
  rw [←sumI_pairs]
  apply sumI_mono; intro j
  unfold active; split
  · rename_i e
    obtain ⟨x,p⟩ := e
    have u := r.valid _ _ _ p
    exact Nat.le_of_eq (side (cert u.1.2).2.1 u.2.1).symm
  exact Nat.zero_le _

theorem two (m : b ∈ carriers L i x) :
    allAt i (fun y => oddHit y b) x = 2 := by
  have s (t : Side) : sum4 (edge t) = 2 := by
    cases t <;> rename_i a <;> revert a <;> decide
  unfold allAt
  simp only [in_line (List.mem_filter.mp m).2]
  exact s _

theorem single (r : Legal L B A) (b : Box d) (i : Fin d) (x : Window d) :
    allAt i (A b i) x ≤ 1 := by
  by_cases e : ∃ v, A b i (put x i v) ≠ 0
  case neg =>
    have no (v) : A b i (put x i v) = 0 := Classical.byContradiction fun q => e ⟨v,q⟩
    simp [allAt,sum4,sum3,no]
  obtain ⟨v,h⟩ := e
  obtain ⟨p,m,_⟩ := r.valid _ _ _ h
  have z := (cert p.2).2.1
  rw [put_twice] at z
  have star : A b i (put x i none) = 0 := by
    apply Classical.byContradiction; intro n
    exact (cert (r.valid _ _ _ n).1.2).2.2 z
  have t := two m
  have f (v) : A b i (put x i v) + oddHit (put x i v) b ≤ 1 := by
    by_cases k : A b i (put x i v) = 0
    · rw [k]; unfold oddHit; omega
    rw [(r.valid _ _ _ k).2.2,Nat.add_zero]; exact r.unit _ _ _
  have c := Corner.absent (List.mem_filter.mp m).1 z
  have := f (some 0); have := f (some 1); have := f (some 2)
  simp only [allAt,sum4,sum3,put_twice] at t ⊢
  omega

theorem streamed (r : Legal L B A) (m : b ∈ L) (x : Window d) (j : Fin d) :
    oddHit x b * allAt j (A b j) x ≤ bit L x j := by
  by_cases e : oddHit x b = 0
  · simp [e]
  have pos : count L x ≠ 0 := fun z => e (Corner.absent m z)
  by_cases q : ∃ v, A b j (put x j v) ≠ 0
  · obtain ⟨v,h⟩ := q
    obtain ⟨p,z,_⟩ := cert (r.valid _ _ _ h).1.2
    rw [field_self] at p
    rw [put_twice] at z
    have f : oddHit x b = 1 := by unfold oddHit at *; omega
    rw [f,Nat.one_mul,bit,ite_eq_left ⟨p,z,pos⟩]
    exact single r b j x
  have no (v) : A b j (put x j v) = 0 := Classical.byContradiction fun h => q ⟨v,h⟩
  simp [allAt,sum4,sum3,no]

theorem masked (r : Legal L B A) (b : Box d) (x : Window d) (j : Fin d) :
    allAt j (A b j) x ≤ active A b j := by
  unfold active; split
  · exact single r b j x
  rename_i n
  have no (v) : A b j v = 0 := Classical.byContradiction fun h => n ⟨v,h⟩
  simp [allAt,sum4,sum3,no]

theorem edges (r : Legal L B A) (b : Box d) (x : Window d) :
    paths A b x ≤ span A b := sumI_mono (masked r b x)

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
