import Ternary.PuffinAcross

/-! Opposite collisions exclude one entry of each other colour. -/
namespace Ternary.Puffin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y δ ε : Letter}

theorem half_frame (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (vk : v≠k) (vo : v≠o) (ko : k≠o)
    (δε : δ≠ε) (δy : δ≠y) (εy : ε≠y)
    (p : cell L s t j α k δ (ink a b l r)=2)
    (q : cell L s t j α o ε (ink a b w z)=2) :
    Tile L s t j a b α l r v ε ∧ Tile L s t j a b α l r o y := by
  have g := (site_info h d e p).1
  have n := (distinct_sites h m d f e vk vo ko p q).1
  have i : cell L s t j α o ε (ink a b l r)=0 := by
    have := duo h d f e n α o ε
    omega
  have b₀ := p.trans g.symm
  exact ⟨across_tile e vk vo ko b₀ i (row_pos h m d f e g o),
    toward_tile e δε δy εy b₀ i (column_pos h m d f e g ε)⟩

/-- Forced rank-six tiles and the exact rear count at the collisions. -/
structure Frame (L : List (Box 6)) (s t j a b : I)
    (α v k o δ ε y l r w z : Letter) : Prop where
  vk : v≠k
  vo : v≠o
  ko : k≠o
  de : δ≠ε
  dy : δ≠y
  ey : ε≠y
  colours : l≠w ∨ r≠z
  left : cell L s t j α k δ (ink a b l r)=2
  right : cell L s t j α o ε (ink a b w z)=2
  countL : Kestrel.count L s t j 3 α k δ=2
  countR : Kestrel.count L s t j 3 α o ε=2
  av : Tile L s t j a b α l r v ε
  ao : Tile L s t j a b α l r o y
  bv : Tile L s t j a b α w z v δ
  bk : Tile L s t j a b α w z k y

end Ternary.Puffin
