import Ternary.SheathbillMatching

/-! Only two matched blanks can occupy the J positions. -/
namespace Ternary.Sheathbill
open Lower Chart
set_option maxHeartbeats 2460000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

theorem Solo.floor (F : Solo L z) (i : I) :
    50+20*many L i≤5*degree L i+4*Xi L i := by
  rcases F.shape i with x|x
  · have := (blank_price F.double F.a F.b F.c x).1; omega
  have := full_hub F.double F.a F.b F.c x; omega

theorem Solo.front (F : Solo L z) (T : C L 3=16) (f : Frame L s u a b c t j) :
    Xi L s=0 ∧ Xi L t=0 ∧ Xi L j=0 ∧ Xij L t j=4 ∧
    nPair L t 2=4 ∧ nPair L j 2=4 ∧ span L t a b c=0 ∧ span L j a b c=0 := by
  have p := reorder f.sep
  have tj := p.2.2.2.2.2.1
  have e : Xi L s=0 := by
    rcases F.shape s with x|x
    · exact x
    have := s_mark f; have := full_hub F.double F.a F.b F.c x; omega
  have w : 200+4*(Xi L t+Xi L j)≤5*D L s a b c := by
    have r := (Cockatiel.readout L p).2.2
    have := F.floor s; have := F.floor a; have := F.floor b; have := F.floor c
    have := F.b; have := s_mark f
    unfold Cockatiel.head at r
    unfold D; omega
  have c₀ := costs F.double F.a F.b F.c T f
  have tn : t≠z := by
    intro b; subst t
    have := F.five
    have := Petrel.solo_edge F.double F.a F.b F.c F.five F.blank _ tj.symm; omega
  have jn : j≠z := by
    intro b; subst j
    have := F.five
    have u := Petrel.solo_edge F.double F.a F.b F.c F.five F.blank _ tj
    rw [Xij_symm] at u; omega
  have x := F.blank t tn; have y := F.blank j jn
  have := F.pair x y; have := F.cap x; have := F.cap y
  have := Jacamar.rows L p
  omega

end Ternary.Sheathbill
