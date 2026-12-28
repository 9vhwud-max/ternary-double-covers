import Ternary.BlackbirdDiagonal

/-! Transporting the same rear words through a second direction. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A pair of transverse directions with one or more selected
letters. The unspecified letter variables are actual letters. -/
def Band (L : List (Box 6)) (s t j : I) (α : Letter) :=
  ∀ u, u≠α → Slot L true s t j u

theorem band_hits (x : Box 6) (b : bit x s=1) (α : Letter) :
    ∃ u, u≠α ∧ ht x s u=1 := Kestrel.meet x b (fun _ => α)

theorem clear_at (h : Double L) (d : Slot L true s t j u) (v : Letter) :
    ∃ w, Kestrel.weak L s t j u v w=0 := by
  apply Classical.byContradiction
  intro p
  have q (w : Letter) : 1≤Kestrel.weak L s t j u v w := by
    have l : Kestrel.weak L s t j u v w≠0 := fun k => p ⟨w,k⟩
    omega
  have z := one_hole h d
  have := q 0; have := q 1; have := q 2
  simp only [Kestrel.surface,sum3] at z
  rcases three_letters v with rfl|rfl|rfl <;> omega

theorem shared (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) :
    ∃ r z : Letter, ∀ u, u≠α → ∀ x∈L, ht x s u=1 →
        back s t j x=0 → ht x a l=1 → ht x b r=1 ∧ ht x c z=1 := by
  obtain ⟨r,z,k⟩ := (diagonal h f (cycleSix e) l).2
  refine ⟨r,z,?_⟩
  intro u n x p i m g
  obtain ⟨w,q⟩ := clear_at h (d u n) v
  obtain ⟨y,py,sy,ty,_,ry,ay⟩ := from_site h (d u n) e q l
  have y' : back t j s y=0 := by rw [← back_rot s t j]; exact ry
  obtain ⟨by',cy⟩ := k y py ty y' ay
  exact ⟨determined h (d u n) e py sy ry ay by' p i m g,
    determined h (d u n) (across_six e) py sy ry ay cy p i m g⟩

end Ternary.Guillemot
