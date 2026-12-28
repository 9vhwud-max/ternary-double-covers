import Ternary.CaciqueDot

/-! Two selected tips cannot fit in the unique transverse vacancy. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem tip_vacant (h : Double L) (d : Slot L true s t j u)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (n : Tip s t j a b u w l r x) (tx : ht x t v=1) :
    cell L t j s v w u (tone a b l r (wing t j s v))=0 := by
  apply vacant_at h f (cycleSix e) p tx n.jx n.sx
  · refine ⟨by rw [← back_rot s t j]; exact n.high,?_⟩
    intro y py q
    obtain ⟨ay,by',fy,wt⟩ := tint q
    have wy : Wing t j s v y := by simpa [wing] using fy
    exact ⟨by rw [wt]; simp [wing,wy],wy.2.1,n.ax.trans ay.symm,
      n.bx.trans by'.symm,match_tip h d f e p n py q⟩
  simp [tone,shade,wing,Wing,n.bs,n.bj]

theorem tip_escape (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) :
    ∃ u w x, u≠α ∧ x∈L ∧ Tip s t j a b u w l r x ∧ ht x t v=0 := by
  obtain ⟨i,k,iα,kα,ik⟩ := Sora.other α
  obtain ⟨w,x,px,n⟩ := find_tip h m d f e p iα
  obtain ⟨z,y,py,o⟩ := find_tip h m d f e p kα
  rcases hit_cases x t v with q|q
  · exact ⟨i,w,x,iα,px,n,q⟩
  rcases hit_cases y t v with q'|q'
  · exact ⟨k,z,y,kα,py,o,q'⟩
  have j₀ := tip_vacant h (d i iα) f e px n q
  have j₁ := tip_vacant h (d k kα) f e py o q'
  have g := eight_cells h f (cycleSix e) l r
  rw [panel_positive h f (cycleSix e) (every_letter h m d f e p v).2.1] at g
  have := two_gaps (single_cell h f (cycleSix e) l r) g j₀ j₁
  exact False.elim (ik this.2)

end Ternary.Cacique
