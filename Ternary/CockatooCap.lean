import Ternary.CockatooPanel

/-! Two row incidences per square give capacity one per colour. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem two_rows (L : List (Box 6)) (s t j a b : I) (u l r : Letter) :
    sum3 (fun v => cutFee L t v (tone a b l r (panel s t j u)))=
      2*total L (tone a b l r (panel s t j u)) :=
  twice_total (fun _ _ q => (panel_info (tint q).2.2.1).2.1)

theorem inside (L : List (Box 6)) (s t j a b : I) (u v l r : Letter) :
    cutFee L t v (tone a b l r (panel s t j u)) ≤
      total L (tone a b l r (chosen s t j u v)) := by
  apply total_le; intro x _
  change ht x t v*_≤_
  by_cases n : tone a b l r (panel s t j u) x=0
  · simp [n]
  obtain ⟨i,k,q,y⟩ := tint n
  obtain ⟨sx,_,jx,bx,c⟩ := panel_info q
  rcases hit_cases x t v with tx|tx
  · simp [tx]
  rw [y,c]
  simp [tone,shade,Tinamou.chosen,i,k,Spread,sx,tx,jx,bx]

theorem panel_cap (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r : Letter) :
    total L (tone a b l r (panel s t j u))≤1 := by
  have g := sum_bound (g:=fun _ => 1) (fun v =>
    Nat.le_trans (inside L s t j a b u v l r) (chosen_pair h d e v l r))
  rw [two_rows] at g
  simp only [sum3] at g
  omega

end Ternary.Cockatoo
