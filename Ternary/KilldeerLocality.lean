import Ternary.KilldeerPins

/-! Two different shared holes would spend more than the available reserve. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem other_hole (h : Double L) (d : Slot L true s t j u)
    (g : Slot L true j s t w) (n : l≠v) (k : weak L s t j u l w=1) :
    7≤total L (away s t j v) := by
  obtain ⟨_,y,z⟩ := alternative h d l w
  have e : cell L s t j u l w (live s t j)=7 := by
    unfold live
    rw [cell_add]
    unfold Kestrel.count at y z
    omega
  rw [← e]
  apply total_le
  intro x p
  rcases hit_cases x s u with i|i
  · simp [i]
  rcases hit_cases x t l with a|a
  · simp [a]
  rcases hit_cases x j w with b|b
  · simp [b]
  by_cases c : live s t j x=0
  · simp [c]
  obtain ⟨r,z⟩ := live_case c
  obtain ⟨m₁,m₂⟩ := (J_shape d p i).2 r
  rw [back_rot s t j,back_rot t j s] at r
  have m₃ := ((J_shape g p b).2 r).1
  have q : ht x t v=0 := by have := (split_hits x t n).1; omega
  simp [i,a,b,z,away,q,small,front,m₁,m₂,m₃,Kestrel.mark]

theorem same_site (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (n : u≠α) (y : r≠α)
    (k : weak L s t j u v z=1) (q : weak L s t j r l w=1)
    (e : Six s t j a b c) :
    u=r ∧ v=l ∧ z=w := by
  have a : v=l := by
    apply Classical.byContradiction
    intro neq
    have := (squeeze h m d f n k e).2
    have := other_hole h (d r y) g (Ne.symm neq) q
    omega
  subst l
  rw [weak_rot L s t j] at k q
  have bb := unique_hole h f k q
  exact ⟨bb.2,rfl,bb.1⟩

end Ternary.Killdeer
