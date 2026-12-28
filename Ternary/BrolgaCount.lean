import Ternary.BrolgaUnion

/-! Exact formulas for visible occurrences and capped multiplicities. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Nest.clipped (D : Nest) (i : Nat) :
    D.limited i + D.common i = D.single i + D.next.single i + D.next.next.single i := by
  let k (x : Box 6) := Kestrel.mark (D.r x) i
  change total D.L _ + total D.L _ = total D.L _ + total D.L _ + total D.L _
  simp only [← total_plus]
  apply Sora.same; intro x _
  change twice i (D.r x) (D.hits x) + ht x D.s D.u*(ht x D.t D.v*(ht x D.j D.w*k x)) =
    ht x D.s D.u*k x+ht x D.t D.v*Kestrel.mark (D.next.r x) i+
      ht x D.j D.w*Kestrel.mark (D.next.next.r x) i
  rw [D.next.rot,D.rot]
  rcases hit_cases x D.s D.u with a|a <;> rcases hit_cases x D.t D.v with b|b <;>
    rcases hit_cases x D.j D.w with c|c <;> by_cases r : D.r x=i <;>
    simp [twice,hits,k,Kestrel.mark,a,b,c,r]

theorem Nest.visibility (D : Nest) :
    D.vis 1+3*D.bends=9+3*D.hole ∧
    D.vis 2+4*D.bends=12+4*D.hole ∧
    D.vis 3+2*D.hole=36+2*D.bends ∧
    D.limited 1+3*D.hole=9 ∧ D.limited 2+4*D.hole=12 := by
  have := D.single_eq; have := D.next.single_eq; have := D.next.next.single_eq
  have := D.along_eq; have := D.next.along_eq; have := D.next.next.along_eq
  have := D.common_eq
  have := D.inclusion 1; have := D.inclusion 2; have := D.inclusion 3
  have := D.clipped 1; have := D.clipped 2
  unfold bends
  omega

end Ternary.Brolga
