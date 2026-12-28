import Ternary.ScoterEnergy

/-! Only the 42-box sections above 129 can overspend. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {B : List (Box 5)}

/-- Count only 42-box sections with at least 130 pair sides. -/
def hot (B : List (Box 5)) :=
  if B.length=42 ∧ 130≤total B pairs then 1 else 0

def excess (B : List (Box 5)) :=
  if B.length=42 then total B pairs-129 else 0

theorem mild (h : Double B) :
    2*total B pairs+C B 0≤6*B.length+12 := by
  have p := Linnet.price h
  unfold Linnet.low at p
  have := size5 B
  have := vol5 h
  rw [sum5 B (fun k => k)]
  omega

theorem charge (h : Double B) :
    total B pairs+123≤6*B.length+2*(if B.length=41 then 1 else 0)+excess B ∧
    excess B≤3*hot B := by
  have r := mild h
  have t := five_exact.2 B h
  by_cases y : B.length=41
  · have p : total B pairs=125 := by
      have := Thorn.minimum_marks h y
      unfold Quill.marks at this
      rw [sum5 B (fun k => k)]
      omega
    simp [excess,hot,y,p]
  by_cases q : B.length=42 <;> by_cases r₀ : 130≤total B pairs <;>
    simp [excess,hot,y,q,r₀] <;> omega

end Ternary.Scoter
