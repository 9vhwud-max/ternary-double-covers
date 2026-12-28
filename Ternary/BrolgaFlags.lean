import Ternary.BrolgaNest

/-! Forty-eight numerical signatures, with no alignment of the rear centres. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def contactOK (q r d : Nat) :=
  (r=1 ∨ r=2) → (0<d → q≤1) ∧ (1<d → q=0)

theorem Nest.flag (D : Nest) {x : Box 6} (p : x∈D.L) (r : D.r x=1 ∨ D.r x=2)
    (q : ht x D.s D.u=1) : bit x D.t=0 ∧ bit x D.j=0 :=
  (J_shape D.one p q).2 r

theorem Nest.admissible (D : Nest) {x : Box 6} (p : x∈D.L) :
    contactOK (D.q x) (D.r x) (D.hits x) := by
  intro r
  have r' : D.next.r x=1 ∨ D.next.r x=2 := by rw [D.rot]; exact r
  have r'' : D.next.next.r x=1 ∨ D.next.next.r x=2 := by rw [D.next.rot]; exact r'
  have n := D.flag p r
  have m : ht x D.t D.v=1 → bit x D.j=0 ∧ bit x D.s=0 := D.next.flag p r'
  have l : ht x D.j D.w=1 → bit x D.s=0 ∧ bit x D.t=0 := D.next.next.flag p r''
  have := Kestrel.bits x D.s; have := Kestrel.bits x D.t; have := Kestrel.bits x D.j
  have := hit_cases x D.s D.u; have := hit_cases x D.t D.v; have := hit_cases x D.j D.w
  unfold q front hits
  omega

theorem Nest.ranges (D : Nest) (x : Box 6) :
    D.q x<4 ∧ D.r x<4 ∧ D.hits x<4 := by
  have a : D.r x≤3 := back_cap D.order x
  have := Kestrel.bits x D.s; have := Kestrel.bits x D.t; have := Kestrel.bits x D.j
  have := hit_cases x D.s D.u; have := hit_cases x D.t D.v; have := hit_cases x D.j D.w
  unfold q front hits
  omega

end Ternary.Brolga
