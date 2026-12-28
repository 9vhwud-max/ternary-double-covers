import Ternary.MotacillaRear

/-! Check a pointwise certificate on a six-bit domain. -/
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
def frontTri (w : Row6) :=
  if w.size=3 ∧ w.S=1 ∧ w.T=1 ∧ w.J=1 then 1 else 0

/-- A pointwise check on six binary flags bounds the sum over the actual list.
In particular, no independence or simplicity assumption is used. -/
theorem Field.compare (D : Field δ₀) (F G : Tariff)
    (h : ∀ s t j a b c : Fin 2, valid6 δ₀ ⟨s,t,j,a,b,c⟩ →
      F ⟨s,t,j,a,b,c⟩ ≤ G ⟨s,t,j,a,b,c⟩) :
    D.pay F ≤ D.pay G := by
  apply total_le
  intro x px
  have b (i : I) : bit x i < 2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  exact h ⟨_,b D.s⟩ ⟨_,b D.t⟩ ⟨_,b D.j⟩ ⟨_,b D.a⟩ ⟨_,b D.b⟩ ⟨_,b D.c⟩ (D.valid px)

end Ternary.Motacilla
