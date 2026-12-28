import Ternary.SunbirdUnion

/-! All transverse minimum-plane intersections have size 21. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem shared38 (h : Double L) (f : Frame L s u a b c t j)
    (g : Frame L t v a b c s j) (p : weak L s t j u v w=1) :
    38≤tax L s t j a b c := by
  have d : Slot L true s t j u := ⟨a,b,c,f⟩
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have r := Blackbird.one_hole h d
  have cap : sum3 (weak L s t j u v)≤1 := by
    simp only [Kestrel.surface,sum3] at r ⊢
    rcases three_letters v with rfl|rfl|rfl <;> omega
  have := Tinamou.row_size h d z v
  have := Tinamou.row_six h d z v
  have := alternative h d v w
  have := union_bound f g w
  omega

/-- No hole can be visible on a second marked axis, regardless of rear order. -/
theorem clean (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (n : Minimum L t v) (w : Letter) : weak L s t j u v w=0 := by
  by_cases p : weak L s t j u v w=1
  · have g := align_hole h f n p
    have := shared38 h f g p
    have := same_centre_cap h m f g
    omega
  unfold weak Kestrel.mark at p ⊢
  split <;> grind

theorem row21 (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (n : Minimum L t v) : rowSize L s t u v=21 := by
  have d : Slot L true s t j u := ⟨a,b,c,f⟩
  rw [Tinamou.row_size h d (Palmchat.switch (Motacilla.rear_cycle f.sep))]
  simp [sum3,clean h m f n]

/-- Every two minimum sections in distinct directions meet in a minimum
four-dimensional section, without assuming a crossing type or an order. -/
theorem all_crossings (h : Double L) (m : L.length=78) (st : s≠t)
    (p : Minimum L s u) (n : Minimum L t v) : rowSize L s t u v=21 := by
  obtain ⟨a,b,c,i,j,f⟩ := frame_of_minimum h p
  rcases only_J h m f st ⟨v,n⟩ with rfl|rfl
  · exact row21 h m f n
  exact row21 h m f.ij n

end Ternary.Sunbird
