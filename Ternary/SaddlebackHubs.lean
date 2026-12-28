import Ternary.SaddlebackDouble

/-! One lower bound valid for every location of both hubs. -/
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

theorem regular (F : Petrel.Fork L r z) (i : I) : 60+5*Xi L i≤3*score L i := by
  by_cases a : i=r
  · subst i; have := F.two; have := two_hub F; omega
  by_cases b : i=z
  · subst i; have := F.three; have := (three_hub F).2; omega
  have x := F.blank i a b
  have := blank F x; have := (Caracara.vertex F.double i).2
  have := F.a; have := F.b; have := F.c; have := one_deg L i
  unfold score S; omega

theorem on_mark (F : Petrel.Fork L r z) (f : Frame L s u a b c t j) :
    90+5*Xi L s≤3*(score L s+S L s) := by
  by_cases q : s=r
  · subst s; have := two_mark F f; have := F.two; omega
  by_cases d : s=z
  · subst s
    have w := (F.upper.1 u).1
    rw [Harrier.src] at w
    have := minimum_ranks (restrict_double F.double z u) f.minimum
    omega
  have x := F.blank s q d
  have := blank F x
  have p := (Honeyeater.marked F.double f).2
  have := F.a; have := F.b; have := F.c; have := one_deg L s
  unfold costN at p
  unfold score S; omega

def totalBill (L : List (Box 6)) (s a b c : I) :=
  score L s+S L s+score L a+score L b+score L c

theorem low (F : Petrel.Fork L r z) (f : Frame L s u a b c t j) :
    295≤3*totalBill L s a b c+5*(Xi L t+Xi L j) := by
  have w := (Cockatiel.readout L (reorder f.sep)).2.2
  have := F.b; have := on_mark F f
  have := regular F a; have := regular F b; have := regular F c
  unfold Cockatiel.head at w
  unfold totalBill; omega

end Ternary.Saddleback
