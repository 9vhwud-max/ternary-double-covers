import Ternary.PrionbirdStrips

/-! A lower bound on the all-pair occurrences at such a crossing. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem gaps_six (e : Six s t j a b c) (L : List (Box 6)) :
    nGap L s 5+nGap L t 5+nGap L j 5+nGap L a 5+nGap L b 5+nGap L c 5=C L 5 := by
  simp only [nGap,C,←total_plus]
  apply Sora.same; intro x _
  by_cases k : pairs x=5
  · have h (i : I) : Chough.gap i 5 x+bit x i=1 := by
      rcases flag_alt x i with u|u <;> simp [Chough.gap,k,u]
    have := h s; have := h t; have := h j
    have := h a; have := h b; have := h c
    have := e.mass x
    rw [ite_eq_left k]
    omega
  simp [Chough.gap,k]

/-- Any pair of transversal minimum planes with the same J positions. -/
theorem Hinge.high (D : Hinge) (m : D.L.length=78) :
    7≤C D.L 6 ∧ C D.L 5+4*C D.L 6≤43 := by
  obtain ⟨p,q,_,_⟩ := D.off m
  have := gaps_six D.order D.L
  have := widths D.order D.L
  have := D.both_missed
  have := axis_price D.cov D.s; have := axis_price D.cov D.a
  have := axis_price D.cov D.b; have := axis_price D.cov D.c
  have := (floor754 D.cov m).1
  have y := (Chough.limit D.cov).1
  unfold Chough.account at y
  omega

end Ternary.Prionbird
