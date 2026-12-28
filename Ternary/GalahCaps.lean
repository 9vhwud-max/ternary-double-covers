import Ternary.GalahWeak

/-! The combined front load is strictly below twelve unless both axes are blank. -/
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

theorem line_cap (F : Petrel.Twin L r z) (i : I) : Xi L i≤3 := by
  by_cases a : i=r
  · subst i; have := F.two; omega
  by_cases b : i=z
  · subst i; have := F.three; omega
  rw [F.blank i a b]; decide

theorem blank_cap (F : Petrel.Twin L r z) (tj : t≠j)
    (x : Xi L t=0) (y : Xi L j=0) : Xij L t j≤6 := by
  have a := Potoo.pair_bank F.double tj
  have b : 8≤sumI (fun i => sumI (Hazel.tax L i)) := by
    have := (fees F).1; unfold taxes at this; omega
  rw [F.c] at a
  simp only [Hazel.tax,x,y,ite_true] at a
  split at a <;> split at a <;> omega

theorem mixed_cap (F : Petrel.Twin L r z) (x : Xi L t≠0) (y : Xi L j=0) :
    Xij L t j≤4 := by
  have v := (fees F).2.2
  have u := sumI_ge (extra L t) j
  change extra L t j≤extras L t at u
  rw [extra,ite_eq_left y] at u
  by_cases a : t=r
  · subst t; omega
  by_cases b : t=z
  · subst t; omega
  exact (x (F.blank t a b)).elim

theorem hub_cap (F : Petrel.Twin L r z) (tj : t≠j) (x : Xi L t≠0) (y : Xi L j≠0) :
    Xij L t j≤2 := by
  have := (fees F).2.2
  by_cases a : t=r
  · subst t
    by_cases b : j=z
    · subst j; omega
    exact (y (F.blank j tj.symm b)).elim
  by_cases b : t=z
  · subst t
    by_cases c : j=r
    · subst j; rw [Xij_symm]; omega
    exact (y (F.blank j c tj.symm)).elim
  exact (x (F.blank t a b)).elim

theorem front_cap (F : Petrel.Twin L r z) (tj : t≠j) :
    (2*Xij L t j+Xi L t+Xi L j<12) ∨
    (Xij L t j=6 ∧ Xi L t=0 ∧ Xi L j=0) := by
  have := line_cap F t; have := line_cap F j
  by_cases x : Xi L t=0
  · by_cases y : Xi L j=0
    · have := blank_cap F tj x y; omega
    have u := mixed_cap F y x; rw [Xij_symm] at u; omega
  by_cases y : Xi L j=0
  · have := mixed_cap F x y; omega
  have := hub_cap F tj x y; omega

end Ternary.Galah
