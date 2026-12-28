import Ternary.BushlarkDual

/-! Multiplicities forced by the actual minimum sections. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem first_plane (h : Double L) (A : C L 0=0) (B : C L 1=3)
    (f : Frame L s u a b c t j) :
    1472≤80*C L 2+24*C L 3 := by
  obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have p : C L 2%2=1 := by have := vol6 h; omega
  have := single (by decide) (by decide) h A B p ⟨st,sj,tj⟩ (lifted f)
  omega

theorem two_planes (h : Double L) (m : L.length=78) (A : C L 0=0) (B : C L 1=3)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    1536≤80*C L 2+24*C L 3 := by
  obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have p : C L 2%2=1 := by have := vol6 h; omega
  have y := lifted g
  have z : Sora.count L t s j=Sora.count L s t j := by
    unfold Sora.count; rw [Sora.cube12]
  rw [z] at y
  have w : 15≤Xij L s j+Xij L t j+Sora.count L s t j := fronts h m f g
  have := fork_bound (by decide) (by decide) h A B p ⟨st,sj,tj⟩ (lifted f) y w
  omega

end Ternary.Bushlark
