import Ternary.GalahCaps

/-! Any surviving front has a sixfold pair and six exactly tight prices. -/
namespace Ternary.Galah
open Lower Chart
set_option maxHeartbeats 2470000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback Sheathbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

theorem off_sum (F : Petrel.Twin L r z) (f : Frame L s u a b c t j) :
    42≤Sheathbill.D L s a b c ∧ (Sheathbill.D L s a b c=42 →
      Sheathbill.degree L a+Wk L a=10 ∧ Sheathbill.degree L b+Wk L b=10 ∧ Sheathbill.degree L c+Wk L c=10) := by
  have p := reorder f.sep
  have w := total_weak F
  rw [p.sum] at w
  have g (i : I) := local_price F.double F.a F.b F.c (line_cap F i)
  have := g a; have := g b; have := g c; have := g s; have := s_mark f
  unfold Sheathbill.D; omega

theorem forces (F : Petrel.Twin L r z) (T : C L 3=16) (f : Frame L s u a b c t j) :
    Sheathbill.D L s a b c=42 ∧ sixFees L t j a b c=66 ∧ Xi L t=0 ∧
    nPair L t 2=6 ∧ span L t a b c=0 := by
  have p := reorder f.sep
  have := front_cap F p.2.2.2.2.2.1
  have := (off_sum F f).1
  have := (sixty_six F.double F.a F.b p).1
  have := at_least_two F.double F.a F.b s
  have := combined f F.b F.c T
  have := (Sheathbill.balance L p F.b F.c).2
  have := Jacamar.rows L p
  omega

theorem no_odd (F : Petrel.Twin L r z) (x : Xi L t=0) (y : Xi L i=0)
    (d : nPair L t 2=6) (v : Xij L t i=0) (w : Sheathbill.degree L i+Wk L i=10) :
    Saddleback.ticket L t i≠11 := by
  have := Sheathbill.no_weak F.a y
  have p := blank_price F.double F.a F.b F.c y
  have := p.2 (by omega)
  unfold Saddleback.ticket Saddleback.S; omega

end Ternary.Galah
