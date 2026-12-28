import Ternary.SaddlebackHubs

/-! A general upper budget retaining all six two-cut prices. -/
namespace Ternary.Saddleback
open Lower Chart
set_option maxHeartbeats 2450000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

def ticket (L : List (Box 6)) (t i : I) :=
  S L t+S L i+Xij L t i+2*Thornbill.edge L t i 3
def sixFees (L : List (Box 6)) (t j a b c : I) :=
  ticket L t a+ticket L t b+ticket L t c+ticket L j a+ticket L j b+ticket L j c

theorem eleven (h : Double L) (A : C L 0=0) (B : C L 1=5) (q : t≠i) : 11≤ticket L t i := by
  have w := Caracara.two_cuts h q
  rw [Kingbird.edge_eq L q,one_deg,one_deg] at w
  unfold ticket S; omega

theorem sixty_six (h : Double L) (A : C L 0=0) (B : C L 1=5) (p : Six s t j a b c) :
    66≤sixFees L t j a b c ∧ (sixFees L t j a b c=66 →
    ticket L t a=11 ∧ ticket L t b=11 ∧ ticket L t c=11) := by
  obtain ⟨_,_,_,_,_,_,ta,tb,tc,ja,jb,jc,_⟩ := p
  have := eleven h A B ta; have := eleven h A B tb; have := eleven h A B tc
  have := eleven h A B ja; have := eleven h A B jb; have := eleven h A B jc
  unfold sixFees; omega

/-- Uses only the frame; no assumption on the seven ranks. -/
theorem high (f : Frame L s u a b c t j) :
    96+sixFees L t j a b c+Xi L t+Xi L j+2*totalBill L s a b c≤
      12*C L 3+8*C L 2+4*C L 1+6*Xij L t j := by
  have p := reorder f.sep
  have := Kingbird.pair_sum L p
  have := (Honeyeater.requirements f).1
  have h₁ := (Cockatiel.readout L p).2.2
  have h₂ := Jacamar.triple_cap L p
  have h₃ := Jacamar.rows L p
  unfold Cockatiel.head at h₁
  unfold Caracara.band Jacamar.crosses bridges at h₂
  unfold Cockatiel.span at h₃
  unfold sixFees ticket totalBill score S; omega

end Ternary.Saddleback
