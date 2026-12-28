import Ternary.PotooSeven

/-! Reduce size 78 to exactly three candidates. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A necessary trichotomy, not a claim of attainment. -/
def three (a b c t e f g : Nat) : Prop :=
  (a=0 ∧ b=5 ∧ c=8 ∧ t=21 ∧ e=24 ∧ f=13 ∧ g=7) ∨
  (a=0 ∧ b=5 ∧ c=10 ∧ t=16 ∧ e=28 ∧ f=12 ∧ g=7) ∨
  (a=2 ∧ b=0 ∧ c=14 ∧ t=15 ∧ e=28 ∧ f=12 ∧ g=7)

theorem three_lists (h : Double L) (m : L.length=78) :
    three (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) (C L 5) (C L 6) := by
  rcases five_lists h m with p|p|⟨x,y,z,_⟩|p|⟨x,y,z,_⟩
  · exact .inl p
  · exact .inr (.inl p)
  · exact (reject_seven h m x y z).elim
  · exact .inr (.inr p)
  exact (reject_two h m x y z).elim

end Ternary.Potoo
