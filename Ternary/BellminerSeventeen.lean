import Ternary.BellminerDouble

/-! Exclude both fifteen-edge rank vectors in dimension six. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The fifteen-edge boundary from Appendix IT is empty. -/
theorem edge17 (h : Double L) (m : L.length=78) (A : C L 0=0) (B : C L 1=3) :
    17≤C L 2 := by
  have y := edge_floor h m A B
  have p : C L 2%2=1 := by have := vol6 h; omega
  by_cases c₂ : C L 2=15
  · rcases (critical h m A B c₂).2 with z|z
    · obtain ⟨s,u,a,b,c,t,j,f⟩ := exists_frame h m
      obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
      have := one192 (by decide) (by decide) h A B (by omega) p ⟨st,sj,tj⟩ (lifted f)
      omega
    obtain ⟨s,t,j,a,b,c,d,e,i,u,v,f,g⟩ := crossing h m z.2.1
    obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
    have q := lifted g
    have l : Sora.count L t s j=Sora.count L s t j := by
      unfold Sora.count; rw [Sora.cube12]
    rw [l] at q
    have w : 15≤Xij L s j+Xij L t j+Sora.count L s t j := fronts h m f g
    have := two244 (by decide) (by decide) h A B (by omega) p ⟨st,sj,tj⟩ (lifted f) q w
    omega
  omega

end Ternary.Bellminer
