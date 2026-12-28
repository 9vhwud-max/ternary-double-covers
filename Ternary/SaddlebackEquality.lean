import Ternary.SaddlebackCharges

/-! Only a matched J pair with six tight tickets could survive. -/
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

theorem choices (F : Petrel.Fork L r z) (tj : t≠j) :
    Xij L t j=0 ∨ (Xij L t j=2 ∧ Xi L t+Xi L j=2) ∨
     (Xij L t j=4 ∧ Xi L t=0 ∧ Xi L j=0) := by
  by_cases tn : t=r
  · subst t
    by_cases jz : j=z
    · subst j; exact .inl F.zero
    have y := F.blank j tj.symm jz
    rw [Xij_symm]; have := F.classes y; have := F.two; omega
  by_cases jn : j=r
  · subst j
    by_cases tz : t=z
    · subst t; rw [Xij_symm]; exact .inl F.zero
    have y := F.blank t tn tz
    have := F.classes y; have := F.two; omega
  by_cases tz : t=z
  · subst t; rw [Xij_symm]; exact .inl (F.classes (F.blank j jn tj.symm)).1
  by_cases jz : j=z
  · subst j; exact .inl (F.classes (F.blank t tn tz)).1
  have := F.blank t tn tz; have := F.blank j jn jz
  have := Bateleur.edge_away F tn jn; omega

theorem equality (F : Petrel.Fork L r z) (T : C L 3=21) (f : Frame L s u a b c t j) :
    Xij L t j=4 ∧ Xi L t=0 ∧ Xi L j=0 ∧ sixFees L t j a b c=66 := by
  have p := reorder f.sep
  have := high f; have := low F f
  have := (sixty_six F.double F.a F.b p).1
  have := choices F p.2.2.2.2.2.1
  have w := (Cockatiel.readout L p).2.2
  have := F.b; have := F.c
  unfold Cockatiel.head at w; omega

end Ternary.Saddleback
