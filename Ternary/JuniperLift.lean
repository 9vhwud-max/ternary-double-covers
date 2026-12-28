import Ternary.JuniperSpoke

/-! Lift the centre line and the A pair through the marked direction. -/
namespace Ternary.Juniper
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The lifted centre line and the lifted A pair in a minimum plane. -/
def linePay (A B C T J : Nat) := if A+B+C+T+J=1 ∧ C=1 then 1 else 0
def edgePay (A B C T J : Nat) := if A=1 ∧ B=1 ∧ C+T+J=0 then 1 else 0

theorem lift_centre (f : Frame L s u a b c t j) :
    3≤nPair L c 1+Xij L s c := by
  have h : Violet.row L s u a b c t j linePay=3 := f.cost linePay
  obtain ⟨_,_,sc,_⟩ := f.sep
  rw [← edge_eq L sc,← h]
  simp only [nPair,Thornbill.edge,Violet.row,←total_plus]
  apply total_le; intro x _
  have := f.sep.mass x
  have := Kestrel.bits x s
  have := hit_cases x s u
  change ht x s u * linePay (bit x a) (bit x b) (bit x c) (bit x t) (bit x j) ≤ _
  unfold linePay Chough.bar bothAt
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> split <;> split <;> omega

theorem lift_pair (f : Frame L s u a b c t j) :
    4≤Xij L a b+tri L s a b := by
  have h : Violet.row L s u a b c t j edgePay=4 := f.cost edgePay
  obtain ⟨_,_,_,_,_,ab,_⟩ := f.sep
  rw [← edge_eq L ab,← h]
  simp only [Kingbird.tri,Thornbill.edge,Violet.row,←total_plus]
  apply total_le; intro x _
  have := f.sep.mass x
  have := Kestrel.bits x s
  have := hit_cases x s u
  change ht x s u * edgePay (bit x a) (bit x b) (bit x c) (bit x t) (bit x j) ≤ _
  unfold edgePay Kingbird.pin bothAt
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> split <;> split <;> omega

end Ternary.Juniper
