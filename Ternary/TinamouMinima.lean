import Ternary.TinamouSize

/-! A J axis has two four-dimensional minima. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Distribution of the three sections on a J axis of a minimum. -/
theorem two_minima (h : Double L) (d : Slot L true s t j u) :
    ∃ l : Letter, ∀ v : Letter, rowSize L s t u v=if v=l then 23 else 21 := by
  obtain ⟨a,b,c,e⟩ : ∃ a b c, Six s t j a b c := by
    obtain ⟨a,b,c,f⟩ := d
    exact ⟨c,a,b,J_order f.sep⟩
  let F := fun v => sum3 (weak L s t j u v)
  have y : F 0 + F 1 + F 2 = 1 := one_hole h d
  obtain ⟨l,k⟩ : ∃ l : Letter, F l=1 := by
    by_cases a : F 0=1
    · exact ⟨0,a⟩
    by_cases b : F 1=1
    · exact ⟨1,b⟩
    exact ⟨2,by omega⟩
  refine ⟨l,?_⟩
  intro v
  rw [row_size h d e]
  change 21+2*F v = _
  split
  · subst v; omega
  next n =>
    rcases three_letters l with rfl|rfl|rfl <;>
      rcases three_letters v with rfl|rfl|rfl <;> first | exact False.elim (n rfl) | omega

end Ternary.Tinamou
