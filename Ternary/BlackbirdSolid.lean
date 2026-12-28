import Ternary.BlackbirdPlane

/-! A nonweak fibre of one minimum plane. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


/-- A nonweak cell in a minimum J plane. -/
structure Solid (L : List (Box 6)) (s t j : I) (u v w : Letter) : Prop where
  six : count L s t j 0 u v w=6
  first : count L s t j 1 u v w=0
  second : count L s t j 2 u v w=0

theorem off_hole (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=0) : Solid L s t j u v w := by
  obtain ⟨p,q,m⟩ := alternative h d v w
  exact ⟨by omega,by omega,by omega⟩

theorem solid_of_point (h : Double L) (d : Slot L true s t j u) {x : Box 6}
    (p : x∈L) (i : ht x s u=1) (k : ht x t v=1) (m : ht x j w=1)
    (n : back s t j x=0) : Solid L s t j u v w := by
  have y := term_cell p i k m (rk s t j 0)
  change rk s t j 0 x ≤ count L s t j 0 u v w at y
  have eq : rk s t j 0 x=1 := by simp [rk,Kestrel.mark,n]
  have := (alternative h d v w).1
  exact off_hole h d (by omega)

theorem Solid.ranks (y : Solid L s t j u v w) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (i : ht x s u=1) (k : ht x t v=1) (m : ht x j w=1) :
    back s t j x=0 ∨ back s t j x=3 := by
  have := back_cap e x
  have := missing_rank y.first p i k m
  have := missing_rank y.second p i k m
  omega

end Ternary.Blackbird
