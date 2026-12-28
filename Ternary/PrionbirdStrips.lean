import Ternary.PrionbirdHinge

/-! Four distinct rank-five contributions for each of two directions. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Hinge.strip_rank (D : Hinge) {x : Box 6} (p : x∈D.L)
    (a : ht x D.a D.v=1) (r : Megapode.strip D.s D.t D.j D.u x≠0) :
    pairs x=5 ∧ bit x D.t=0 := by
  obtain ⟨_,t,j,y⟩ := strip_info r
  have q : back D.a D.t D.j x=3 := by
    have k := J_shape D.two p a
    have b := back_cap (swapS D.order) x
    omega
  rw [back_eq D.order x] at y
  rw [back_eq (swapS D.order) x] at q
  have := D.order.mass x
  have := Kestrel.bits x D.s; have := Kestrel.bits x D.a
  have := Kestrel.bits x D.b; have := Kestrel.bits x D.c
  omega

theorem Hinge.missed (D : Hinge) : 4≤nGap D.L D.t 5 := by
  rw [← strip_four D.cov D.one D.order D.v]
  apply total_le; intro x p
  change ht x D.a D.v * Megapode.strip D.s D.t D.j D.u x≤Chough.gap D.t 5 x
  rcases hit_cases x D.a D.v with y|y
  · simp [y]
  by_cases r : Megapode.strip D.s D.t D.j D.u x=0
  · simp [r]
  obtain ⟨k,t⟩ := D.strip_rank p y r
  obtain ⟨l,_,j,b⟩ := strip_info r
  simp [Chough.gap,Megapode.strip,rk,Kestrel.mark,y,k,t,l,j,b]

theorem Hinge.both_missed (D : Hinge) :
    4≤nGap D.L D.t 5 ∧ 4≤nGap D.L D.j 5 :=
  ⟨D.missed,D.turn.missed⟩

end Ternary.Prionbird
