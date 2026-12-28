import Ternary.MotacillaBounds

/-! Degree and codegree costs in a fixed orientation. -/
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
def lineAt (i k : Pos) := if i=k then 1 else 0
def onRear (i : Pos) := i=.A ∨ i=.B ∨ i=.C

variable {D : Field δ₀} {k₁ : Pos}

theorem Oriented.line (p : Oriented D k₁) (i : Pos) :
    nPair D.L (D.axisAt i) 1=3*lineAt i k₁ := by
  by_cases t : i=k₁
  · subst i
    simpa [lineAt] using p.1
  simpa [lineAt,t] using p.2 _ (D.sep t)

theorem Oriented.forced (p : Oriented D k₁) :
    82-(3*lineAt .T k₁+3*lineAt .J k₁)≤D.pay front82 := by
  have y := D.total82
  have t : nPair D.L D.t 1=3*lineAt .T k₁ := p.line .T
  have j : nPair D.L D.j 1=3*lineAt .J k₁ := p.line .J
  omega

theorem Oriented.low3 (p : Oriented D k₁) (i : Pos) :
    3-3*lineAt i k₁≤D.pay (deg6 i 2) := by
  rw [D.deg]
  have := (basic_degrees D.cov D.size D.dbl (D.axisAt i)).1
  have := p.line i
  omega

theorem Oriented.low81 (p : Oriented D k₁) (i : Pos) :
    81-24*lineAt i k₁≤D.pay (lower81 i) := by
  unfold lower81
  simp only [D.add,D.mul,D.deg]
  have := (basic_degrees D.cov D.size D.dbl (D.axisAt i)).2.1
  have := p.line i
  omega

theorem Oriented.low12 (p : Oriented D k₁) (i j : Pos) (l : i≠j) :
    12-3*lineAt i k₁-3*lineAt j k₁≤D.pay (lower12 i j) := by
  unfold lower12
  simp only [D.add,D.mul,D.deg,D.joint]
  have := cross12 D.cov D.size D.dbl (D.sep l)
  have := p.line i
  have := p.line j
  omega

end Ternary.Motacilla
