import Ternary.CockatooColours

/-! Separating the two types of masks in a row. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The extra pair on a row, singleton along the row index. -/
def rim (s t j : I) (u v : Letter) : Weight :=
  fun x => if bit x t=0 then Tinamou.chosen s t j u v x else 0

theorem row_account (L : List (Box 6)) (s t j a b : I) (u v l r : Letter) :
    total L (tone a b l r (rim s t j u v))+
      cutFee L t v (tone a b l r (panel s t j u))=
      total L (tone a b l r (Tinamou.chosen s t j u v)) := by
  unfold cutFee; rw [← total_plus]
  apply Sora.same; intro x _
  change _ + ht x t v * _=_
  rcases flag_alt x t with bt|bt
  · simp [rim,tone,shade,bt,panel]
  by_cases n : Spread s t j u v x
  · obtain ⟨sx,tx,jx,bx⟩ := n
    simp [rim,tone,shade,panel,Tinamou.chosen,Spread,rk,Kestrel.mark,sx,tx,bt,jx,bx]
  by_cases y : panel s t j u x=0
  · simp [rim,tone,shade,y,Tinamou.chosen,n,bt]
  obtain ⟨sx,_,jx,bx,_⟩ := panel_info y
  have z : ht x t v=0 :=
    (hit_cases x t v).resolve_right (fun tx => n ⟨sx,tx,jx,bx⟩)
  simp [rim,tone,shade,Tinamou.chosen,n,bt,z]

theorem pair_account {F : Weight} (p : ∀ x∈L, F x≠0 → bit x t=1) (v : Letter) :
    total L (shade t v F)+cutFee L t v F=total L F := by
  unfold cutFee; rw [← total_plus]
  apply Sora.same; intro x px
  change _ + ht x t v * _=_
  by_cases n : F x=0
  · simp [shade,n]
  rw [omitted (p x px n)]
  by_cases k : v=notch x t
  · simp [shade,k]
  simp [shade,k,Ne.symm k]

end Ternary.Cockatoo
