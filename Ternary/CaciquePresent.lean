import Ternary.CockatooVacancy

/-! Rank five cannot supply a column complement for a repeated colour. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem panel_positive (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c)
    (p : 1≤cutFee L s u (ink a b l r)) :
    total L (tone a b l r (panel s t j u))=1 := by
  obtain ⟨x,g,n⟩ := obtain_point p
  change 0<ht x s u * ink a b l r x at n
  rcases hit_cases x s u with sx|sx
  · simp [sx] at n
  rw [sx,Nat.one_mul] at n
  obtain ⟨_,px,ax,bx⟩ := ink_data (Nat.ne_of_gt n)
  obtain ⟨_,tx,jx,rx⟩ := full_axes e px
  have y := Sora.term g (tone a b l r (panel s t j u))
  have : tone a b l r (panel s t j u) x=1 := by
    simp [tone,shade,ax,bx,panel,sx,tx,jx,rx,rk,Kestrel.mark]
  have := panel_cap h d e l r
  omega

theorem no_dye_j (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) :
    total L (hue a b j l r)=0 := by
  have n := one_fee h m d f e (cycleSix (cycleSix e))
    (fun l r y u => (every_letter h m d f e y u).2.2)
    (fun l r => Starling.rotate (Starling.rotate (hue_apart h m d f e j l r))) l r
  simp [Towhee.used,p] at n
  omega

end Ternary.Cacique
