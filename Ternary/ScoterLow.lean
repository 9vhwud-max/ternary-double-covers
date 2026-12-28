import Ternary.ScoterReduction

/-! Six low triples for any hot section. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def Low (a b c : Nat) : Prop :=
  (a=0 ∧ b=3 ∧ (c=8 ∨ c=10 ∨ c=12)) ∨ (a=0 ∧ b=5 ∧ c=7) ∨
  (a=2 ∧ b=0 ∧ c=11) ∨ (a=2 ∧ b=2 ∧ c=6)

theorem narrow {a b c r : Nat} (v : a+2*b+4*c+8*r=486)
    (p : 6≤3*a+2*b) (q : 90≤15*a+14*b+6*c)
    (l : 36≤6*a+4*b+3*c) (t : 17*a+10*b+4*c≤78) :
    Low a b c := by
  have u : a=0 ∨ a=2 := by omega
  rcases u with u|u
  · have y : b=3 ∨ b=5 := by omega
    rcases y with y|y
    · exact .inl ⟨u,y,by omega⟩
    · exact .inr (.inl ⟨u,y,by omega⟩)
  have y : b=0 ∨ b=2 := by omega
  rcases y with y|y
  · exact .inr (.inr (.inl ⟨u,y,by omega⟩))
  exact .inr (.inr (.inr ⟨u,y,by omega⟩))

theorem low_high {B : List (Box 5)} (h : Double B) (m : B.length=42)
    (hi : 130≤total B pairs) : Low (C B 0) (C B 1) (C B 2) ∧
    8*C B 5+17*C B 0+10*C B 1+4*C B 2≤118 := by
  rw [sum5 B (fun k => k)] at hi
  have := size5 B
  have := vol5 h
  have := Chough.child h
  exact ⟨narrow (r:=C B 3+2*C B 4+4*C B 5) (by omega) (Yarrow.layers5 h).1
    (Yarrow.layers5 h).2.1 (Petrel.five h).1 (by omega),by omega⟩

end Ternary.Scoter
