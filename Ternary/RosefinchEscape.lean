import Ternary.RosefinchDecompose

/-! A connected obstruction in any deficient cover. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem obstacle (h : DawnMix.Mixed L M) (x : L≠[]) (a : L.length+M.length≤2^j) :
    ∃ C, Island L C ∧ Twice C ∧ 10≤C.length ∧
      (2^j*C.length<CometCore.weight C ∨
        2^j*C.length=CometCore.weight C ∧ ¬Panel C) := by
  obtain ⟨A,p,g,e⟩ := islands (mixed_even h)
  have q : DawnMix.Mixed A.flatten M := by
    intro y;rw [←perm_hit p];exact h y
  have u := p.length_eq
  have y : A.flatten≠[] := List.length_pos_iff.mp (by
    rw [←u];exact List.length_pos_iff.mpr x)
  obtain ⟨C,m,k⟩ : ∃ C∈A, ¬ReadyGroup C := by
    apply Classical.byContradiction;intro no
    have := strict q g (fun C m => Classical.byContradiction (fun w => no ⟨C,m,w⟩)) y
    omega
  refine ⟨_,e _ m,all_twice q g m,?_,?_⟩
  · exact Nat.le_of_not_gt (fun r => k (nine_ready (g C m) (by omega)))
  by_cases b : 2^j*C.length<CometCore.weight C
  · exact .inl b
  have z : 2^j*C.length≤CometCore.weight C :=
    Nat.le_of_not_gt (fun r => k ⟨by omega,fun w => False.elim (by omega)⟩)
  exact .inr ⟨by omega,fun v => k ⟨by omega,fun _ => v⟩⟩

theorem connected_nine (h : Double L) (s : ∀ C, Island L C → C.length≤9) :
    2^j+1≤L.length := by
  apply Nat.le_of_not_gt;intro k
  have q : DawnMix.Mixed L [] := fun t => by simpa [tally] using h t
  have ne : L≠[] := by
    rintro rfl
    have v (n) : Nonempty (Point n) := by
      induction n with
      | zero => exact ⟨()⟩
      | succ n ih => exact ⟨(0, Classical.choice ih)⟩
    have := h (Classical.choice (v j))
    simp [tally] at this
  obtain ⟨C,x,_,g,_⟩ := obstacle q ne (by simp; omega)
  have := s _ x
  omega

end Ternary.Rosefinch
