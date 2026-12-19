import Ternary.JointCounts

/-!
# Directed parity constraints between two coordinates

When the empty support and the one-coordinate support at `i` are absent,
cutting along `i` gives three sections with odd rank-one totals.  Whether
a particular direction `j` contributes odd parity to any of those sections
governs the cost of the shared two-coordinate support.
-/
namespace Ternary.Joint
open Lower Chart

variable {d : Nat}

theorem keep (i j : Fin (d+1)) (hn : i ≠ j) :
    ∃ k : Fin d, ∀ x : Box (d+1), axis (shrink x i) k = axis x j := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => exact ⟨j,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,hk⟩ := ih i j (by intro e; subst j; contradiction)
        exact ⟨k.succ,fun x => hk x.2⟩

/-- The count in direction `j` after cutting `i` at letter `v`. -/
def Y (L : List (Box d)) (i j : Fin d) (v : Fin 3) :=
  total L (fun x => if i = j then 0 else
    if pairs x = isPair (axis x i) + 1 then (axis x i).hit v * isPair (axis x j) else 0)

theorem one_cut (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    C (restrictList L i v) 0 ≤ C L 0 + Xi L i := by
  unfold C Xi
  rw [restrict_total, ← total_plus]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [Side.hit,isPair] <;> grind

theorem two_cut (L : List (Box (d+1))) (i j : Fin (d+1)) (hn : i ≠ j) (v : Fin 3) :
    ∃ k : Fin d, Y L i j v = Xi (restrictList L i v) k := by
  obtain ⟨k,hk⟩ := keep i j hn
  refine ⟨k,?_⟩
  unfold Y Xi
  rw [restrict_total]
  apply congrArg (total L); funext x
  simp only [hn, ite_false,hk,pairs_shrink x i]
  grind

private theorem plain_mod (L : List (Box d)) :
    total L (fun x => 2^pairs x) % 4 = (C L 0 + 2*C L 1) % 4 := by
  unfold C
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total_cons]
    match pairs x with
    | 0 => simp; omega
    | 1 => simp; omega
    | k+2 => simp [Nat.pow_add]; omega

theorem sumY (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    sumI (fun j => Y L i j v) = C (restrictList L i v) 1 := by
  unfold Y C
  rw [restrict_total, sumI_swap]
  apply congrArg (total L); funext x
  have aux (f : Fin (d+1) → Nat) :
      sumI (fun j => if i = j then 0 else f j) + f i = sumI f := by
    have e : (fun j => (if i = j then 0 else f j) + f i * (if j = i then 1 else 0)) = f := by
      funext j; by_cases h : i=j <;> simp [h,Ne.symm]
    have t := congrArg sumI e
    rwa [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at t
  have t := aux (fun j => if pairs x = isPair (axis x i)+1 then
      (axis x i).hit v * isPair (axis x j) else 0)
  by_cases e : pairs x = isPair (axis x i)+1
  · simp only [e,ite_true,sumI_mul,sumI_pairs] at t ⊢
    rw [show pairs (shrink x i) = 1 by have := pairs_shrink x i; omega, ite_eq_left rfl]
    cases eb : axis x i <;> simp [eb, isPair] at t ⊢ <;> omega
  · simp only [e,ite_false] at t ⊢
    simp [sumI_zero,show pairs (shrink x i) ≠ 1 by have := pairs_shrink x i; omega]

theorem odd_row {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    (i : Fin d) (hi : Xi L i = 0) (v : Fin 3) :
    sumI (fun j => Y L i j v) % 2 = 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hp := plain_mod (restrictList L i v)
    have he := one_cut L i v
    have hv := volume (restrict_double h i v)
    have ho : 3^d % 2 = 1 := by
      clear h ha hi he hp hv L i
      induction d with
      | zero => rfl
      | succ d ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
    rw [sumY]
    omega

theorem Y_ne_one {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    (i : Fin d) (hi : Xi L i = 0) (j : Fin d) (v : Fin 3) :
    Y L i j v ≠ 1 := by
  by_cases hn : i = j
  · simp [Y, hn,total_const]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,hk⟩ := two_cut L i j hn v
    rw [hk]
    apply Xi_no_one (restrict_double h i v)
    have := one_cut L i v; omega

theorem Y_sum (L : List (Box d)) (i j : Fin d) (hn : i ≠ j) :
    sum3 (Y L i j) = Xi L j + 2*Xij L i j := by
  cases d
  · exact Fin.elim0 i
  unfold sum3 Y Xij Xi
  simp only [hn, ite_false, ← total_scale, ← total_plus]
  apply congrArg (total L); funext x
  split
  · rw [← Nat.add_mul, ← Nat.add_mul, side_mass]
    cases e : axis x i <;> simp [e,isPair] at * <;> grind
  · obtain ⟨k,hk⟩ := keep i j hn
    have le := sumI_ge (fun l => isPair (axis (shrink x i) l)) k
    rw [sumI_pairs,hk x] at le
    have h := pairs_shrink x i
    cases e : axis x i <;> cases f : axis x j <;> simp [e,f,isPair] at * <;> grind

theorem Y_cap (L : List (Box d)) (i j : Fin d) (hn : i ≠ j) (v : Fin 3) :
    Y L i j v ≤ Xi L j + Xij L i j := by
  unfold Y Xij Xi
  simp only [hn, ite_false, ← total_plus]
  apply total_le
  intro x _
  cases axis x i <;> simp [isPair,Side.hit] <;> grind

private def Z (L : List (Box d)) (i j : Fin d) (v w : Fin 3) :=
  total L (fun x => if pairs x = isPair (axis x i) + isPair (axis x j)
    then (axis x i).hit v * (axis x j).hit w else 0)

private theorem cross_mod {L : List (Box d)} (h : Double L) (i j : Fin d) (hn : i ≠ j)
    (v w : Fin 3) : Z L i j v w % 2 = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,hk⟩ := keep i j hn
    cases d with
    | zero => exact Fin.elim0 k
    | succ d =>
      have hp := even (restrict_double (restrict_double h i v) k w)
      rw [freq_zero] at hp
      suffices Z L i j v w = C (restrictList (restrictList L i v) k w) 0 by rwa [this]
      unfold Z C
      rw [restrict_total,restrict_total]
      apply congrArg (total L); funext x
      rw [pairs_shrink x i, pairs_shrink (shrink x i) k,hk]
      grind

private theorem cross_le (L : List (Box d)) (i j : Fin d) (hn : i ≠ j)
    (v w : Fin 3) : Z L i j v w ≤ C L 0 + Xi L i + Xi L j + Xij L i j := by
  unfold Z C Xi Xij
  simp only [hn, ite_false, ← total_plus]
  apply total_le
  intro x _
  cases axis x i <;> cases axis x j <;> simp [isPair,Side.hit] <;> grind

private theorem cross_ge (L : List (Box d)) (i j : Fin d) (hn : i ≠ j)
    (v w : Fin 3) :
    Y L i j v + Y L j i w ≤ Xi L i + Xi L j + Xij L i j + Z L i j v w := by
  unfold Y Z Xi Xij
  simp only [hn,Ne.symm hn, ite_false, ← total_plus]
  apply total_le
  intro x _
  cases axis x i <;> cases axis x j <;> simp [isPair,Side.hit] <;> grind

/-- A directed incidence records an odd one-direction count in a section. -/
def arrow (L : List (Box d)) (i j : Fin d) : Prop := ∃ v, Y L i j v % 2 = 1

theorem arrow_cost {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    {i j : Fin d} (hn : i ≠ j) (hi : Xi L i = 0) (hj : Xi L j = 0)
    (p : arrow L i j) : 3 ≤ Xij L i j := by
  obtain ⟨v,hv⟩ := p
  have := Y_ne_one h ha i hi j v
  have := Y_cap L i j hn v
  omega

theorem both_cost {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    {i j : Fin d} (hn : i ≠ j) (hi : Xi L i = 0) (hj : Xi L j = 0)
    (p : arrow L i j) (q : arrow L j i) : 4 ≤ Xij L i j := by
  obtain ⟨v,hv⟩ := p
  obtain ⟨w,hw⟩ := q
  have := Y_ne_one h ha i hi j v
  have := Y_ne_one h ha j hj i w
  have := cross_mod h i j hn v w
  have := cross_le L i j hn v w
  have := cross_ge L i j hn v w
  omega

end Ternary.Joint
