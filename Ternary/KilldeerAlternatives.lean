import Ternary.KilldeerLocality

/-! A four-minimum block can have only two hole patterns. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def Together (L : List (Box 6)) (s t j : I) (u r : Letter) :=
  ∃ l z, weak L s t j u l z=1 ∧ weak L s t j r l z=1

theorem two_choices (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (n : u≠α) (y : r≠α) (k : u≠r)
    (e : Six s t j a b c) :
    Together L s t j u r ∨ weak L s t j u v w=1 ∨ weak L s t j r v w=1 := by
  rcases dichotomy h m (d u n) (d r y) f k with p|⟨z,hz⟩
  · exact .inl p
  rcases dichotomy h m (d u n).swap (d r y).swap g.swap k with ⟨a,b,x₁,x₂⟩|⟨l,hl⟩
  · rw [weak_flip L s j t] at x₁ x₂
    exact .inl ⟨b,a,x₁,x₂⟩
  rw [weak_flip L s j t,weak_flip L s j t] at hl
  right
  rcases hz with p|p <;> rcases hl with q|q
  · rw [← (same_site h m d f g n n p q e).2.2]; exact .inl p
  · exact False.elim (k (same_site h m d f g n y p q e).1)
  · exact False.elim (k (same_site h m d f g y n p q e).1.symm)
  rw [← (same_site h m d f g y y p q e).2.2]; exact .inr p

end Ternary.Killdeer
