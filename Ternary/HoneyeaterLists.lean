import Ternary.HoneyeaterReserve

/-! Only five complete rank vectors remain, each with seven full masks. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- All seven rank counts, not just the first three. -/
def five (a b c t e f g : Nat) : Prop :=
  (a=0 ∧ b=5 ∧ c=8 ∧ t=21 ∧ e=24 ∧ f=13 ∧ g=7) ∨
  (a=0 ∧ b=5 ∧ c=10 ∧ t=16 ∧ e=28 ∧ f=12 ∧ g=7) ∨
  (a=0 ∧ b=7 ∧ c=5 ∧ t=20 ∧ e=27 ∧ f=12 ∧ g=7) ∨
  (a=2 ∧ b=0 ∧ c=14 ∧ t=15 ∧ e=28 ∧ f=12 ∧ g=7) ∨
  (a=2 ∧ b=2 ∧ c=9 ∧ t=19 ∧ e=27 ∧ f=12 ∧ g=7)

theorem low (h : Double L) (m : L.length=78) :
    (C L 0=0 ∧ C L 1=5 ∧ (C L 2=8 ∨ C L 2=10)) ∨
    (C L 0=0 ∧ C L 1=7 ∧ C L 2=5) ∨
    (C L 0=2 ∧ C L 1=0 ∧ (C L 2=12 ∨ C L 2=14)) ∨
    (C L 0=2 ∧ C L 1=2 ∧ C L 2=9) := by
  have := both_caps h m
  have x : ∃ r : Nat, C L 0+2*C L 1+4*C L 2=8*r+2 := by
    have := vol6 h
    exact ⟨(C L 0+2*C L 1+4*C L 2)/8,by omega⟩
  obtain ⟨r,d⟩ := x
  have := Hazel.base_price h
  have q : 108≤18*C L 0+14*C L 1+6*C L 2 :=
    Avocet.even_price (by decide) (by decide) h
  by_cases A : C L 0=0
  · have := Caracara.no_three h m A
    have u : C L 1≤8 := by omega
    by_cases B : C L 1=5
    · have := (sparse_axes h A).1 B
      exact Or.inl ⟨A,B,by omega⟩
    have g : C L 1=7 := by omega
    have := Avocet.seven (by decide) h A g
    exact Or.inr (Or.inl ⟨A,g,by omega⟩)
  have a₀ : C L 0=2 := by omega
  have w : C L 1=0 ∨ C L 1=2 := by omega
  right; right
  rcases w with l|l
  · exact Or.inl ⟨a₀,l,by omega⟩
  exact Or.inr ⟨a₀,l,by omega⟩

end Ternary.Honeyeater
