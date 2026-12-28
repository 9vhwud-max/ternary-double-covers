import Ternary.GooseDistinct

/-! Ruling out all orders, including interchange of the two A positions. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem no_order (r : Sparse L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  obtain ⟨td,te,ti,_,_,de,di,ds,dj,ei,es,ej,is₀,ij,_⟩ := g.sep
  have p : (d=a ∧ e=b ∧ i=c) ∨ (d=b ∧ e=a ∧ i=c) ∨
      (d=c ∧ e=b ∧ i=a) ∨ (d=b ∧ e=c ∧ i=a) ∨
      (d=c ∧ e=a ∧ i=b) ∨ (d=a ∧ e=c ∧ i=b) := by
    have := all d; have := all e; have := all i; grind -lia
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact equal_centre r m f g
  · exact equal_centre r m f g.ab
  · exact distinct_centre r m f g
  · exact distinct_centre r m f g.ab
  · exact distinct_centre r m f.ab g
  exact distinct_centre r m f.ab g.ab

theorem no_J (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (n : Minimum L t v) : False := by
  obtain ⟨_,_,_,st,_⟩ := f.sep
  cases Violet.reverse r.cov n st.symm (f.main r.cov) with
  | main g => exact no_order r m f g

theorem same_axis (r : Sparse L) (m : L.length=78) (p : Ready L s) (q : Ready L t) :
    s=t := by
  apply Classical.byContradiction; intro st
  obtain ⟨u,n⟩ := p
  obtain ⟨a,b,c,i,j,f⟩ := frame_of_minimum r.cov n
  have y := only_J r.cov m f st q
  obtain ⟨v,w⟩ := q
  rcases y with y|y
  · subst t; exact no_J r m f w
  subst t; exact no_J r m f.ij w

end Ternary.Goose
