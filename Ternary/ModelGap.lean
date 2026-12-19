import Ternary.ModelPairs
import Ternary.SevenStar
import Ternary.PullOff

/-!
# A second, genuinely simultaneous obstruction
The integral one-step solution cannot come from a cover. Its eight ordinary
cuts would force a matching. Each matched pair consumes five rank-three
occurrences avoiding the centre; there are only sixteen such occurrences.
-/
namespace Ternary.Joint
open Lower Chart
variable {L : List (Box 9)} {s : Fin 9}

theorem keep_Y (L : List (Box 9)) (i j : Fin 9) (ne : i ≠ j)
    (v : Fin 3) (k : Fin 8) (hk : ∀ x : Box 9, axis (shrink x i) k = axis x j) :
    Y L i j v = Xi (restrictList L i v) k := by
  unfold Y Xi
  rw [restrict_total]
  apply congrArg (total L); funext x
  simp only [ne, ite_false,hk,pairs_shrink x i]
  grind

private theorem unique_max (a : Fin 9 → Nat) {i j : Fin 9}
    (ha : sumI a = 5) (hi : a i = 5) (hj : a j = 5) : i = j := by
  by_cases he : i=j
  · exact he
  have hl := sumI_ge (fun k => if k=j then 0 else a k) i
  rw [ite_eq_right he] at hl
  have := erase_one a j
  omega

/-- The centre has three rank-one boxes, no rank-two box. Every other
axis has rank-two degree five and a section of type (0,7,7). -/
def pattern (L : List (Box 9)) (s : Fin 9) : Prop :=
  C L 0 = 0 ∧ C L 1 = 3 ∧ Xi L s = 3 ∧ sumI (Xij L s) = 0 ∧
    ∀ i, i ≠ s → sumI (Xij L i) = 5 ∧
      ∃ v, C (restrictList L i v) 1 = 7 ∧ C (restrictList L i v) 2 = 7

private theorem force_partner (h : Double L) (hp : pattern L s) (i : Fin 9) (hi : i ≠ s) :
    ∃ j, j ≠ i ∧ j ≠ s ∧ Xij L i j = 5 ∧ 5 ≤ off3 L i j s := by
  obtain ⟨ha,hb,hs,hz,ho⟩ := hp
  have his : Xij L i s = 0 := by
    rw [Xij_symm]
    have := sumI_ge (Xij L s) i; omega
  have hi0 : Xi L i = 0 := by
    have := erase_one (Xi L) s
    rw [sum_Xi] at this
    have ht := sumI_ge (fun k => if k=s then 0 else Xi L k) i
    rw [ite_eq_right hi] at ht
    omega
  obtain ⟨ht,v,hv,hc⟩ := ho i hi
  obtain ⟨j,hjs,hji,hx,hy,hy'⟩ := model_pairs h ha hb hs hi0 hi his ht hv
  refine ⟨j,hji,hjs,hx,?_⟩
  obtain ⟨j',hj'⟩ := keep i j (Ne.symm hji)
  obtain ⟨s',hs'⟩ := keep i s hi
  rw [keep_Y L i j (Ne.symm hji) v j' hj'] at hy
  rw [keep_Y L i s hi v s' hs'] at hy'
  have ne : j' ≠ s' := by intro e; subst j'; omega
  have he : C (restrictList L i v) 0 = 0 := by have := one_cut L i v; omega
  have hg := seven_star (restrict_double h i v) he hv hc ne hy hy'
  exact Nat.le_trans hg (pull_off hji ne hs' hj' (by rw [(ho j hjs).1,Xij_symm,hx]))

theorem forced_twenty (h : Double L) (hp : pattern L s) : deg3 L s + 20 ≤ C L 3 := by
  classical
  have ex (i : Fin 9) : ∃ j, i ≠ s → j ≠ i ∧ j ≠ s ∧ Xij L i j = 5 ∧ 5 ≤ off3 L i j s := by
    by_cases e : i = s
    · exact ⟨i,fun h => (h e).elim⟩
    obtain ⟨j,hj⟩ := force_partner h hp i e
    exact ⟨j,fun _ => hj⟩
  let f := fun i => Classical.choose (ex i)
  have hf (i : Fin 9) (hi : i ≠ s) :
      f i ≠ i ∧ f i ≠ s ∧ Xij L i (f i) = 5 ∧ 5 ≤ off3 L i (f i) s :=
    Classical.choose_spec (ex i) hi
  have invol (i : Fin 9) (hi : i ≠ s) : f i ≠ i ∧ f i ≠ s ∧ f (f i) = i := by
    obtain ⟨hne,hns,hx,_⟩ := hf i hi
    refine ⟨hne,hns,unique_max (Xij L (f i)) (hp.2.2.2.2 _ hns).1 (hf _ hns).2.2.1 ?_⟩
    rw [Xij_symm,hx]
  have hu := triple_cap L s f invol
  have hl := sumI_mono (fun i => show (if i=s then 0 else 5) ≤
      (if i=s then 0 else off3 L i (f i) s) by
    by_cases e : i=s
    · simp [e]
    · simpa [e] using (hf i e).2.2.2)
  have hc := erase_one (fun _ => 5) s
  rw [show sumI (fun _ : Fin 9 => 5) = 45 by rfl] at hc
  omega

/-- Directly compare the checked model's marginals with a purported
realization. No assumption about the particular incidence matrix is used. -/
theorem not_joint_model (h : Double L)
    (hx : ∀ k : Fin 10, C L k.val = Model.count Model.parent k.val)
    (hz : ∀ i, Xi L i = Model.count (Model.halves i) 1 ∧
      sumI (Xij L i) = Model.count (Model.halves i) 2 ∧
      deg3 L i = Model.count (Model.halves i) 3)
    (hy : ∀ (i : Fin 9) (v : Fin 3) (k : Fin 9),
      C (restrictList L i v) k.val = Model.count (Model.sections i v) k.val) : False := by
  have hp : pattern L 0 := by
    refine ⟨hx 0,hx 1,(hz 0).1,(hz 0).2.1,?_⟩
    intro i hi
    refine ⟨?_,2,?_,?_⟩
    · rw [(hz i).2.1,Model.halves,ite_eq_right hi]; rfl
    · have hh := hy i 2 1
      rw [Model.sections,ite_eq_right hi] at hh
      exact hh
    · have hh := hy i 2 2
      rw [Model.sections,ite_eq_right hi] at hh
      exact hh
  have hg := forced_twenty h hp
  have : C L 3 = 36 := hx 3
  have : deg3 L 0 = 20 := (hz 0).2.2
  omega

end Ternary.Joint
