import Ternary.WattlebirdLift

/-! No size-78 cover starts with zero, three and eleven. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem exists_frame (h : Double L) (m : L.length=78) :
    ∃ s u x y z t j, Frame L s u x y z t j := by
  have z := remaining_marks h m
  have q : ∃ s, Ready L s := by
    apply Classical.byContradiction; intro n
    have v (s : I) : many L s=0 := by
      have k : ¬0<many L s := fun x => n ⟨s,(count_axis L s).2.2 x⟩
      omega
    simp [sumI,v] at z
  obtain ⟨s,u,p⟩ := q
  exact ⟨s,u,frame_of_minimum h p⟩

theorem exclude (h : Double L) (m : L.length=78)
    (a : C L 0=0) (b : C L 1=3) : 13≤C L 2 := by
  by_cases c : C L 2=11
  · let r : Sparse L := ⟨h,a,b,c⟩
    obtain ⟨s,u,x,y,z,t,j,f⟩ := exists_frame h m
    have := at_least_26 r f
    have := r.triples m f.sep
    omega
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := Sora.getHub h a b y r
  obtain ⟨f,F⟩ := Wagtail.routing H
  have := Wagtail.residue_total H F
  have := vol6 h
  omega

theorem lower79 (h : Double L) (a : C L 0=0) (b : C L 1=3) (c : C L 2≤11) :
    79≤L.length := by
  have := Umber.lower6 h
  by_cases m : L.length=78
  · have := exclude h m a b
    omega
  omega

end Ternary.Wattlebird
