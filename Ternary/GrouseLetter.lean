import Ternary.GrouseAbsent

/-! Selecting a real rank-two parent and identifying its transverse coordinate. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem common_letter {x y : Box 6} (p : bit x s=1) (q : bit y s=1) :
    ∃ u, ht x s u=1 ∧ ht y s u=1 := by
  apply Classical.byContradiction
  intro no
  have a (u : Letter) : ht x s u+ht y s u≤1 := by
    have := hit_cases x s u; have := hit_cases y s u
    have l : ¬(ht x s u=1 ∧ ht y s u=1) := fun w => no ⟨u,w⟩
    omega
  have z := hit_sum x s; have w := hit_sum y s
  unfold sum3 at z w
  have := a 0; have := a 1; have := a 2
  omega

theorem witness (p : 1≤nPair L s 2) :
    ∃ x ∈ L, pairs x=2 ∧ bit x s=1 := by
  apply Classical.byContradiction
  intro no
  have y : nPair L s 2 = total L (fun _ => 0) := by
    apply on_list
    intro x q
    unfold Chough.bar
    split
    · rename_i k
      exact False.elim (no ⟨x,q,k⟩)
    rfl
  rw [y,total_const] at p
  omega

theorem centre (f : Frame L s u a b c t j) {x : Box 6} (p : x∈L)
    (k : pairs x=2) (e : bit x s=1) (z : ht x s u=1)
    (d : s≠i) (r : bit x i=1) : i=c := by
  have h := (rails f p z).1 (by omega)
  have := f.sep.mass x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  rcases q i with l|l|l|l|l|l
  · exact False.elim (d l.symm)
  · rw [l] at r; omega
  · rw [l] at r; omega
  · exact l
  · rw [l] at r; omega
  rw [l] at r; omega

end Ternary.Grouse
