import Ternary.MotacillaCases

/-! The incidence and rank budgets as linear functionals. -/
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
def deg23 (i : Pos) (w : Row6) := deg6 i 2 w+deg6 i 3 w
def front82 (w : Row6) := deg23 .T w+deg23 .J w+2*deg23 .S w
def lower81 (i : Pos) (w : Row6) := 11*deg6 i 2 w+6*deg6 i 3 w
def lower33 (i : Pos) (w : Row6) := 4*deg6 i 2 w+3*deg6 i 3 w
def lower14 (i : Pos) (w : Row6) := 2*deg6 i 2 w+deg6 i 3 w
def lower24 (i : Pos) (w : Row6) := 3*deg6 i 2 w+2*deg6 i 3 w
def lower12 (i j : Pos) (w : Row6) :=
  deg6 i 2 w+deg6 j 2 w+joint6 i j 2 w+2*joint6 i j 3 w

theorem Field.base (D : Field δ₀) :
    D.pay (layer6 2)=11 ∧ D.pay (layer6 3)=22 ∧
    3≤D.pay (deg6 .S 2) ∧ D.pay (deg6 .S 2)≤6 ∧ 20≤D.pay (deg23 .S) := by
  obtain ⟨_,_,e,t,_⟩ := ranks78 D.cov D.size D.dbl
  obtain ⟨_,u,v,_,w⟩ := minimum20 D.cov D.size D.dbl
  unfold deg23
  simp only [D.add,D.layer,D.deg]
  exact ⟨e,t,u,v,w⟩

theorem Field.band (D : Field δ₀) : ∃ α, Band D.L D.s D.t D.j α := by
  obtain ⟨α,x,y⟩ := third_letter D.u D.v
  refine ⟨α,?_⟩
  intro w q
  have k : ∀ a b c d : Letter, a≠d → b≠d → a≠b → c≠d → c=a ∨ c=b := by decide +kernel
  rcases k D.u D.v w α x y D.uv q with r|r
  · rw [r]; exact ⟨_,_,_,D.fst⟩
  rw [r]; exact ⟨_,_,_,D.snd⟩

theorem Field.total82 (D : Field δ₀) :
    82≤D.pay (front82)+nPair D.L D.t 1+nPair D.L D.j 1 := by
  obtain ⟨α,d⟩ := D.band
  have y := low82 D.cov D.size D.dbl d D.order
  unfold Mesite.degree at y
  unfold front82 deg23
  simp only [D.add,D.mul,D.deg,axisAt]
  omega

end Ternary.Motacilla
