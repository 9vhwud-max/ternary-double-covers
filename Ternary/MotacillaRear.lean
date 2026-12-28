import Ternary.MotacillaEdges

/-! The remaining costs for a normalized support table. -/
namespace Ternary.Motacilla
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
variable {D : Field δ₀} {k₁ : Pos}

theorem Field.rear (D : Field δ₀) {i : Pos} (q : onRear i) :
    Thornbill.Rear D.L (D.axisAt i) := by
  obtain ⟨α,d⟩ := D.band
  obtain ⟨x,y,z⟩ := rear_three D.cov D.size D.dbl d D.order
  rcases q with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

theorem Oriented.low33 (p : Oriented D k₁) (i : Pos) (q : onRear i) :
    33-12*lineAt i k₁≤D.pay (lower33 i) := by
  unfold lower33
  simp only [D.add,D.mul,D.deg]
  have := rear33 D.cov D.size D.dbl (D.rear q)
  have := p.line i
  omega

theorem Oriented.low14 (p : Oriented D k₁) (i : Pos) (q : onRear i) :
    14-4*lineAt i k₁≤D.pay (lower14 i) := by
  unfold lower14
  simp only [D.add,D.mul,D.deg]
  have := (integral D.cov D.size D.dbl (D.rear q) (p.line i)).1
  omega

theorem Oriented.low24 (p : Oriented D k₁) (i : Pos) (q : onRear i) :
    24-8*lineAt i k₁≤D.pay (lower24 i) := by
  unfold lower24
  simp only [D.add,D.mul,D.deg]
  have := (integral D.cov D.size D.dbl (D.rear q) (p.line i)).2
  omega

theorem Oriented.centre1 (p : Oriented D k₁) :
    3-3*lineAt .C k₁≤D.pay (joint6 .S .C 2) := by
  have := D.c_line
  have : nPair D.L D.c 1=3*lineAt .C k₁ := p.line .C
  omega

theorem Oriented.centre2 {D : Field true} (p : Oriented D k₁) :
    3-3*lineAt .A k₁≤D.pay (joint6 .S .A 2) := by
  have := D.a_line
  have : nPair D.L D.a 1=3*lineAt .A k₁ := p.line .A
  omega

end Ternary.Motacilla
