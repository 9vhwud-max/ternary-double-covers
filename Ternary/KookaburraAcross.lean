import Ternary.KookaburraPrices

/-! Nine pairs of crossing cuts cost at least five hundred and two units. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def along (L : List (Box 6)) (s a b c : I) :=
  cutPL L s a+cutPL L s b+cutPL L s c

def mix9 (L : List (Box 6)) (s t j a b c : I) :=
  (cutPL L s a+cutPL L t a+cutPL L j a)+
  (cutPL L s b+cutPL L t b+cutPL L j b)+
  (cutPL L s c+cutPL L t c+cutPL L j c)

theorem along170 (h : Double L) (f : Frame L s u a b c t j) :
    170≤along L s a b c := by
  have := cut58 h f; have := cut58 h f.ab
  have := Groundjay.two_axes h f.sep.2.2.1
  unfold along; omega

theorem along_same (L : List (Box 6)) (x : Six s a b c t j) (y : Six t d e i s j) :
    along L t d e i=along L t a b c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := x
  obtain ⟨td,te,ti,_,_,de,di,ds,dj,ei,es,ej,is₀,ij,_⟩ := y
  have p : (d=a ∧ e=b ∧ i=c) ∨ (d=b ∧ e=a ∧ i=c) ∨
      (d=c ∧ e=b ∧ i=a) ∨ (d=b ∧ e=c ∧ i=a) ∨
      (d=c ∧ e=a ∧ i=b) ∨ (d=a ∧ e=c ∧ i=b) := by
    have := all d; have := all e; have := all i; grind -lia
  unfold along
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem mix502 (h : Double L) (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    502≤mix9 L s t j a b c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ja,jb,jc,_⟩ := reorder f.sep
  have p := along170 h f; have q := along170 h g
  rw [along_same L f.sep g.sep] at q
  have := Groundjay.two_axes h ja
  have := Groundjay.two_axes h jb
  have := Groundjay.two_axes h jc
  unfold along at p q
  unfold mix9
  omega

end Ternary.Kookaburra
