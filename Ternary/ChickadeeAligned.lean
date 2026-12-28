import Ternary.ChoughOrientation

/-! Three minimum planes with common J positions. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- All three minimum planes choose one fixed J pair. -/
def Aligned (L : List (Box 6)) (s t j : I) := ∀ u, Slot L true s t j u

theorem parallel_width (h : Double L) (d : Violet.Full L s) :
    depth L s=123 ∧ many L s=3 := by
  have k := (depth_min h s).2.mpr d
  have := count_cost h s
  have := (count_axis L s).1
  exact ⟨k,by omega⟩

theorem Aligned.all (d : Aligned L s t j) : Violet.Full L s := by
  intro u
  obtain ⟨_,_,_,f⟩ := d u
  exact f.minimum

theorem Aligned.turn (d : Aligned L s t j) : Aligned L s j t :=
  fun u => (d u).swap

theorem touches (x : Box 6) (s : I) : ∃ u, ht x s u=1 := by
  have k := hit_sum x s
  unfold sum3 at k
  rcases hit_cases x s 0 with a|a
  · rcases hit_cases x s 1 with b|b
    · have := hit_cases x s 2
      exact ⟨2,by omega⟩
    exact ⟨1,b⟩
  exact ⟨0,a⟩

theorem Aligned.form (d : Aligned L s t j) {x : Box 6} (p : x∈L) :
    (back s t j x=0 → bit x t=1 ∧ bit x j=1) ∧
    (back s t j x=1 ∨ back s t j x=2 → bit x t=0 ∧ bit x j=0) := by
  obtain ⟨v,r⟩ := touches x s
  exact J_shape (d v) p r

theorem on_list {α : Type} {A : List α} {f g : α → Nat}
    (e : ∀ x, x∈A → f x=g x) : total A f=total A g :=
  Nat.le_antisymm (total_le _ _ _ (fun x p => Nat.le_of_eq (e x p)))
    (total_le _ _ _ (fun x p => Nat.le_of_eq (e x p).symm))

end Ternary.Chickadee
