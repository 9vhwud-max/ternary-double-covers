import Ternary.BlackbirdSixteen

/-! The rear words at a minimum plane form a repeated diagonal. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


theorem obtain_point {f : Weight} (q : 0<total L f) :
    ∃ x∈L, 0<f x := by
  apply Classical.byContradiction
  intro g
  have y : total L f=total L (fun _ => 0) := by
    apply Sora.same
    intro x p
    have n : ¬0<f x := fun r => g ⟨x,p,r⟩
    omega
  rw [y,total_const,Nat.zero_mul] at q
  omega

theorem from_site (h : Double L) (d : Slot L true s t j u) (e : Six s t j a b c)
    (m : weak L s t j u v w=0) (l : Letter) :
    ∃ x∈L, ht x s u=1 ∧ ht x t v=1 ∧ ht x j w=1 ∧
      back s t j x=0 ∧ ht x a l=1 := by
  have z := per_site h d e l v w
  have pos : 0<cell L s t j u v w (pointsAt s t j a l) := by omega
  obtain ⟨x,p,k⟩ := obtain_point pos
  refine ⟨x,p,?_⟩
  have := hit_cases x s u; have := hit_cases x t v; have := hit_cases x j w
  have := hit_cases x a l
  unfold pointsAt rk Kestrel.mark at k
  by_cases b : back s t j x=0
  · refine ⟨?_,?_,?_,b,?_⟩ <;> apply Classical.byContradiction <;> intro n <;>
      first | rw [show ht x s u=0 by omega] at k; simp at k
            | rw [show ht x t v=0 by omega] at k; simp at k
            | rw [show ht x j w=0 by omega] at k; simp at k
            | rw [show ht x a l=0 by omega] at k; simp at k
  simp [b] at k

/-- The twelve points use just three rear words. Every letter
in any one rear column selects a word repeated four times. -/
theorem diagonal (h : Double L) (d : Slot L true s t j u) (e : Six s t j a b c)
    (l : Letter) : cutFee L s u (pointsAt s t j a l)=4 ∧
    ∃ r z : Letter, ∀ x∈L, ht x s u=1 → back s t j x=0 → ht x a l=1 →
      ht x b r=1 ∧ ht x c z=1 := by
  have m := four_per_letter h d e l
  refine ⟨m,?_⟩
  have pos : 0<cutFee L s u (pointsAt s t j a l) := by omega
  obtain ⟨x,p,k⟩ := obtain_point pos
  have b' : ht x s u=1 ∧ back s t j x=0 ∧ ht x a l=1 := by
    rcases hit_cases x s u with v|v <;> rcases hit_cases x a l with w|w <;>
      unfold ht at v w ⊢ <;> simp [pointsAt,ht,rk,Kestrel.mark,v,w] at k ⊢ <;> grind
  obtain ⟨r,br⟩ := touches x b
  obtain ⟨z,cz⟩ := touches x c
  refine ⟨r,z,?_⟩
  intro y q g n f
  exact ⟨determined h d e p b'.1 b'.2.1 b'.2.2 br q g n f,
    determined h d (across_six e) p b'.1 b'.2.1 b'.2.2 cz q g n f⟩

end Ternary.Blackbird
