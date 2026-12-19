import Ternary.MatchPairs
import Ternary.JointNine

/-! Counting rank-three boxes over a matching of four non-central axes. -/
namespace Ternary.Joint
open Lower Chart
variable {s i j : Fin 5} {L : List (Box 5)} {f : Fin 5 → Fin 5}

def N (L : List (Box 5)) (s : Fin 5) := total L (fun x =>
  if pairs x = 3 ∧ isPair (axis x s) = 0 then 1 else 0)

def O (L : List (Box 5)) (s i j : Fin 5) := total L (fun x =>
  if pairs x = 3 ∧ isPair (axis x s) = 0 ∧ isPair (axis x i) = 1 ∧
     isPair (axis x j) = 1 then 1 else 0)

def D (L : List (Box 4)) (s j : Fin 4) := total L (fun x =>
  if pairs x = 2 ∧ isPair (axis x s) = 0 ∧ isPair (axis x j) = 1 then 1 else 0)

def E (L : List (Box 4)) (s j : Fin 4) := D L j s

theorem O_symm (L : List (Box 5)) (s i j : Fin 5) : O L s i j = O L s j i := by
  unfold O
  simp [and_comm]

private theorem pair_bit (x : Box 5) (i : Fin 5) : isPair (axis x i) ≤ 1 := by
  cases axis x i <;> simp [isPair]

private theorem matched (hm : Matching L s f) {x : Box 5}
    (hx : x ∈ L) (hr : pairs x = 2) (a : Fin 5) (ha : isPair (axis x a) = 1) :
    a ≠ s ∧ isPair (axis x (f a)) = 1 := by
  have nb : ∃ b, b ≠ a ∧ isPair (axis x b) = 1 := by
    apply Classical.byContradiction
    intro hn
    have h : (fun i => isPair (axis x i)) = fun i => if i=a then 1 else 0 := by
      funext i
      by_cases he : i=a
      · simp [he,ha]
      · have hi := pair_bit x i
        have : isPair (axis x i) ≠ 1 := fun p => hn ⟨i,he,p⟩
        rw [ite_eq_right he]
        omega
    have := congrArg sumI h
    rw [sumI_pairs,sumI_delta] at this
    omega
  obtain ⟨b,hb,hp⟩ := nb
  have pos : 0 < Xij L a b := by
    rw [Xij,ite_eq_right (Ne.symm hb)]
    have aux {A : List (Box 5)} (mem : x ∈ A) : 0 < total A (fun y =>
        if pairs y = 2 then isPair (axis y a)*isPair (axis y b) else 0) := by
      induction A with
      | nil => contradiction
      | cons y A ih =>
        rw [total_cons]
        rcases List.mem_cons.mp mem with e|e
        · subst y; simp [hr,ha,hp];omega
        · have := ih e; omega
    exact aux hx
  rw [hm.2.2] at pos
  by_cases h : a ≠ s ∧ b = f a
  · exact ⟨h.1, h.2 ▸ hp⟩
  · simp [h] at pos

theorem N_eq (hc : C L 2 = 8) (hm : Matching L s f) :
    sum3 (fun v => C (restrictList L s v) 2) + 2*N L s = 8 + 2*C L 3 := by
  rw [per_axis, ← hc]
  unfold N C
  simp only [← total_scale, ← total_plus]
  apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;>
    have ht := matched hm hx <;>
    have hn : pairs x = 2 → isPair (axis x s) ≠ 1 :=
      fun he hs => (ht he s hs).1 rfl
  all_goals
    rw [pairs_shrink x s] at hn ⊢
    cases e : axis x s <;> simp [isPair,e] at hn ⊢ <;> grind

theorem O_lift (hm : Matching L s f) (hc : C L 2 = 8) {i j : Fin 5}
    (hi : i ≠ s) (hj : j = f i) {s' j' : Fin 4}
    (eqv : ∀ x : Box 5, axis (shrink x i) s' = axis x s)
    (eqw : ∀ x : Box 5, axis (shrink x i) j' = axis x j) :
    sum3 (fun v => D (restrictList L i v) s' j') = 2*O L s i j ∧
    (∀ v, D (restrictList L i v) s' j' ≤ O L s i j) ∧
    (∀ v, 2*(O L s i j + E (restrictList L i v) s' j') + 4 ≤
      sum3 (fun w => C (restrictList L i w) 2)) := by
  have hji : f j = i := by rw [hj,hm.1]
  have ne : i ≠ j := fun he => hi ((hm.2.1 i).mp (hj.symm.trans he.symm))
  have hv : Xij L i j = 4 := by rw [hm.2.2,ite_eq_left ⟨hi,hj⟩]
  have hr {x : Box 5} (hx : x ∈ L) (hp : pairs x = 2) :
      (isPair (axis x i) = 1 ↔ isPair (axis x j) = 1) ∧ isPair (axis x s) = 0 := by
    have ht := matched hm hx hp
    have ha : isPair (axis x s) ≠ 1 := fun hs => (ht s hs).1 rfl
    have := pair_bit x s
    exact ⟨⟨fun h => hj.symm ▸ (ht i h).2,fun h => hji ▸ (ht j h).2⟩,by omega⟩
  have hf (v : Fin 3) : D (restrictList L i v) s' j' = total L (fun x =>
      (axis x i).hit v * (if pairs x = 3 ∧ isPair (axis x s)=0 ∧ isPair (axis x i)=1 ∧
        isPair (axis x j)=1 then 1 else 0)) := by
    rw [D, restrict_total]
    apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;>
      have hh := hr hx
    all_goals
      rw [eqv,eqw]
      rw [pairs_shrink x i] at hh ⊢
      cases e : axis x i <;> simp [isPair,e] at hh ⊢ <;> grind
  refine ⟨?_,?_,?_⟩
  · simp only [sum3,hf,O,← total_plus,← Nat.add_mul,side_mass,← total_scale]
    apply congrArg (total L)
    funext x
    by_cases e : isPair (axis x i) = 1 <;> simp [e]
  · intro v
    rw [hf,O]
    apply total_le
    intro x _
    have he : (axis x i).hit v ≤ 1 := by cases axis x i <;> simp [Side.hit] <;> grind
    exact Nat.le_trans (Nat.mul_le_mul_right _ he) (Nat.le_of_eq (Nat.one_mul _))
  · intro v
    rw [per_axis]
    have h4 : total L (fun x => if pairs x = 2 ∧ isPair (axis x i) = 0 then 1 else 0) = 4 := by
      suffices he : total L (fun x => if pairs x = 2 ∧ isPair (axis x i) = 0 then 1 else 0) +
          Xij L i j = C L 2 by omega
      rw [Xij,ite_eq_right ne,C,← total_plus]
      apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;>
        have := hr hx
      all_goals
        cases e : axis x i <;> simp [isPair,e] at this ⊢ <;> grind
    conv => lhs; arg 2; rw [← h4]
    simp only [O,E,D,restrict_total,eqv,eqw,← total_scale,← total_plus]
    apply total_le
    intro x hx
    have he : (axis x i).hit v ≤ 1 := by cases axis x i <;> simp [Side.hit] <;> grind
    have hh := hr hx
    rw [pairs_shrink x i] at hh ⊢
    cases ei : axis x i <;> cases ej : axis x j <;> cases es : axis x s <;>
      simp [isPair,ei,ej,es] at hh he ⊢ <;> grind

end Ternary.Joint
