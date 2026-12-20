import Ternary.ForkCountReserve

/-! The deletion from each rank can minimize a different directional
score. No enumeration of the product of choices is needed. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x : Window d}

private theorem minimal (L : List (Box d)) (f : Fin d → Nat) (i : Fin d) :
    ∃ j, rank L j = rank L i ∧ ∀ k, rank L k = rank L i → f j ≤ f k := by
  suffices ∀ n, (∃ j, rank L j = rank L i ∧ f j = n) →
      ∃ j, rank L j = rank L i ∧ ∀ k, rank L k = rank L i → f j ≤ f k from
    this (f i) ⟨i,rfl,rfl⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨j,q,rfl⟩
    by_cases b : ∃ k, rank L k = rank L i ∧ f k < f j
    · obtain ⟨k,p,v⟩ := b; exact ih _ v ⟨k,p,rfl⟩
    exact ⟨j,q,fun k p => Nat.le_of_not_lt fun h => b ⟨k,p,h⟩⟩

noncomputable def least (L : List (Box d)) (f : Fin d → Nat) (i : Fin d) :=
  Classical.choose (minimal L f i)

noncomputable def floor (L : List (Box d)) (f : Fin d → Nat) (i : Fin d) :=
  if sumI (component L i) = 5 then f (least L f i) else 0

noncomputable def fiveMask (L : List (Box d)) (i : Fin d) :=
  if sumI (component L i) = 5 then 1 else 0

theorem floor_le (L : List (Box d)) (f : Fin d → Nat) {i j : Fin d}
    (e : rank L j = rank L i) : floor L f i ≤ f j := by
  unfold floor; split
  · exact (Classical.choose_spec (minimal L f i)).2 j e
  exact Nat.zero_le _

private theorem commute {n : Nat} (f : Fin n → Fin d → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction n with
  | zero => simp [sumI,sumI_zero]
  | succ n ih =>
    rw [sumI]
    simp only [sumI,sumI_add]
    exact congrArg (_ + ·) (ih fun i => f i.succ)

private theorem along {i j : Fin d} (p : Path L i j) : rank L i ≤ rank L j := by
  induction p with
  | nil => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (ordered _ _ e)

theorem realize (five : Five L) (f : Fin d → Nat) :
    ∃ A, Cut41 L A ∧ sumI (floor L f) = 5 * sumI (fun i => drop A i * f i) := by
  let g := least L f
  have keep (i) : rank L (g i) = rank L i := (Classical.choose_spec (minimal L f i)).1
  have same (i j) (a : rank L i = rank L j) : g i = g j := by
    have h (r s : Nat)
        (p : ∃ j, rank L j = r ∧ ∀ k, rank L k = r → f j ≤ f k)
        (q : ∃ j, rank L j = s ∧ ∀ k, rank L k = s → f j ≤ f k)
        (b : r=s) : Classical.choose p = Classical.choose q := by subst s; rfl
    exact h _ _ _ _ a
  let X (i) := sumI (component L i) ≤ 4 ∨ i ≠ g i
  refine ⟨X,trim five keep same,?_⟩
  let W (i j) := drop X j * f j * component L j i
  have row (i) : sumI (W i) = floor L f i := by
    have u (j) : W i j = floor L f i * (if j=g i then 1 else 0) := by
      by_cases a : rank L j = rank L i
      · have e := Nat.le_antisymm (same_block_size a) (same_block_size a.symm)
        have t : W i j = drop X j * f j := by simp [W,component,same_component a]
        rw [t]
        by_cases q : j=g i
        · have v : drop X j = fiveMask L i := by
            have := five i
            unfold drop X fiveMask
            rw [e, same j i a]
            split <;> split <;> omega
          rw [v,ite_eq_left q,q,Nat.mul_one]
          unfold fiveMask floor; split <;> simp [g]
        have : drop X j = 0 := by simp [drop,X,same j i a,q]
        rw [this,ite_eq_right q,Nat.zero_mul,Nat.mul_zero]
      have no : ¬(Path L j i ∧ Path L i j) :=
        fun p => a (Nat.le_antisymm (along p.1) (along p.2))
      have neq : j ≠ g i := fun t => a (t.symm ▸ keep i)
      simp [W,component,no,neq]
    rw [funext u,sumI_mul,sumI_delta,Nat.mul_one]
  have col (j) : sumI (fun i => W i j) = 5 * (drop X j * f j) := by
    unfold W; rw [sumI_mul]
    by_cases a : X j
    · simp [drop,a]
    have b : ¬ sumI (component L j) ≤ 4 := fun p => a (.inl p)
    have := five j
    rw [show sumI (component L j) = 5 by omega,Nat.mul_comm]
  rw [←funext row,commute W,funext col,sumI_mul]

theorem minimum_score (cov : Double L) (five : Five L) :
    300 * 4^d + 5 * reserveTotal L ≤
      300 * (2^d * L.length) + sumI (floor L (score L)) := by
  obtain ⟨A,c,h⟩ := realize five (score L)
  have := cut_score cov c; rw [h]; omega

private theorem joint (sm : L.length < 2^d) {C' : Nat} {f : Fin d → Nat}
    (b : 300 * 4^d + 5 * C' ≤ 300 * (2^d * L.length) + sumI (floor L f)) :
    ∃ i, sumI (component L i) = 5 ∧
      ∀ j, rank L j = rank L i →
      300 * (2^d * (2^d-L.length)) + 5 * C' ≤ sumI (fiveMask L) * f j := by
  let W := sumI (fiveMask L)
  let F := floor L f
  let C := 300 * (2^d * (2^d-L.length)) + 5 * C'
  have q : C ≤ sumI F := by
    have p := Nat.mul_le_mul_left (2^d) (Nat.le_of_lt sm)
    rw [←Nat.mul_pow,show 2*2=4 by decide] at p
    unfold C F
    rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]; omega
  have pos : 0 < C := Nat.lt_of_lt_of_le
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.sub_pos_of_lt sm))) (Nat.le_add_right _ _)
  have choice : ∃ i, sumI (component L i) = 5 ∧ C ≤ W * F i := by
    by_cases w : W = 0
    · have z (i) : F i = 0 := by
        have e : fiveMask L i ≤ W := sumI_ge _ _
        unfold fiveMask at e; unfold F floor; split <;> split at e <;> first | rfl | omega | contradiction
      rw [funext z,sumI_zero] at q; omega
    apply Classical.byContradiction
    intro no
    have t (i) : W * F i ≤ (C-1) * fiveMask L i := by
      by_cases p : sumI (component L i) = 5
      · have := Nat.lt_of_not_ge (show ¬ C ≤ W * F i from fun h => no ⟨i,p,h⟩)
        rw [fiveMask,ite_eq_left p,Nat.mul_one]; omega
      simp [F,floor,p]
    have r := sumI_mono t
    rw [sumI_mul,sumI_mul,Nat.mul_comm (C-1)] at r
    have e : sumI F ≤ C-1 := Nat.le_of_mul_le_mul_left r (Nat.pos_of_ne_zero w)
    omega
  obtain ⟨i,p,v⟩ := choice
  exact ⟨i,p,fun j t => Nat.le_trans v (Nat.mul_le_mul_left _ (floor_le _ _ t))⟩

theorem simultaneous (cov : Double L) (five : Five L) (sm : L.length < 2^d) :
    ∃ i, sumI (component L i) = 5 ∧
      ∀ j, rank L j = rank L i →
      300 * (2^d * (2^d-L.length)) + 5 * reserveTotal L ≤ sumI (fiveMask L) * score L j :=
  joint sm (minimum_score cov five)

theorem minimum_rows (cov : Double L) (five : Five L) :
    300 * 4^d + 5 * safeReserve L ≤
      300 * (2^d * L.length) + 60 * sumI (floor L (rows L)) := by
  obtain ⟨A,c,h⟩ := realize five (rows L)
  have := cut_rows cov c; rw [h]; omega

theorem simultaneous_rows (cov : Double L) (five : Five L) (sm : L.length < 2^d) :
    ∃ i, sumI (component L i) = 5 ∧
      ∀ j, rank L j = rank L i →
      300 * (2^d * (2^d-L.length)) + 5 * safeReserve L ≤ 60 * (sumI (fiveMask L) * rows L j) := by
  let f := fun j => 60 * rows L j
  obtain ⟨A,c,h⟩ := realize five f
  have b : 300 * 4^d + 5 * safeReserve L ≤ 300 * (2^d * L.length) + sumI (floor L f) := by
    have := cut_rows cov c
    rw [h]; simp only [f,Nat.mul_left_comm (drop A _) 60,sumI_mul]
    omega
  obtain ⟨i,p,v⟩ := joint sm b
  refine ⟨i,p,fun j t => ?_⟩
  rw [Nat.mul_left_comm 60]; exact v j t

end Ternary.Active.Refine.Cascade.ForkCount
