import Ternary.StarlingFour

/-! Full parents pinned to a collision cell. -/
namespace Ternary.Puffin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y δ ε : Letter}

/-- A full parent with specified two transverse omissions. -/
def Tile (L : List (Box 6)) (s t j a b : I) (α l r k y : Letter) :=
  ∃ x∈L, ink a b l r x=1 ∧ ht x s α=1 ∧ notch x t=k ∧ notch x j=y

theorem forced_cell {F : Weight} {x : Box 6} (px : x∈L) (p : F x=1)
    (g : cell L s t j α k δ F=total L F) :
    ht x s α=1 ∧ ht x t k=1 ∧ ht x j δ=1 := by
  have n := Sora.flawless (by
    intro z _
    rcases hit_cases z s α with i|i <;> rcases hit_cases z t k with f|f <;>
      rcases hit_cases z j δ with h|h <;> simp [i,f,h]) g px
  rcases hit_cases x s α with i|i <;> rcases hit_cases x t k with f|f <;>
    rcases hit_cases x j δ with h|h <;> simp [p,i,f,h] at n ⊢

theorem third_notch {x : Box 6} (p : bit x i=1)
    (q : ht x i k=1) (f : ht x i o=1)
    (vk : v≠k) (vo : v≠o) (ko : k≠o) : notch x i=v := by
  have y := hit_sum x i
  rw [Sora.perm3 _ vk.symm vo.symm ko] at y
  exact unique_notch p (by omega)

theorem some_strip {F : Weight} (p : 1≤strip L s t α o F) :
    ∃ x∈L, 0<F x ∧ ht x t o=1 := by
  obtain ⟨x,q,n⟩ := obtain_point p
  change 0<ht x s α*(ht x t o*F x) at n
  rcases hit_cases x s α with i|i <;> rcases hit_cases x t o with g|g <;>
    simp [i,g] at n
  exact ⟨x,q,n,g⟩

end Ternary.Puffin
