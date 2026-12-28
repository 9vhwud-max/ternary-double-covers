import Ternary.FirecrestWidth

/-! Two minimum planes using the same two J axes. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Two different marked planes with the same two J positions.
The A positions and centres need not be ordered. -/
structure Hinge where
  L : List (Box 6)
  s : I
  t : I
  j : I
  a : I
  b : I
  c : I
  u : Letter
  v : Letter
  cov : Double L
  order : Six s t j a b c
  one : Slot L true s t j u
  two : Slot L true a t j v

theorem swapS (z : Six s t j a b c) : Six a t j s b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,r⟩ := z
  refine ⟨ta.symm,ja.symm,sa.symm,ab,ac,tj,st.symm,tb,tc,
    sj.symm,jb,jc,sb,sc,bc,?_⟩
  intro i; rcases r i with p|p|p|p|p|p <;> simp [p]

theorem swapT (z : Six s t j a b c) : Six s j t a b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,r⟩ := z
  refine ⟨sj,st,sa,sb,sc,tj.symm,ja,jb,jc,ta,tb,tc,ab,ac,bc,?_⟩
  intro i; rcases r i with p|p|p|p|p|p <;> simp [p]

def Hinge.rev (D : Hinge) : Hinge :=
  ⟨D.L,D.a,D.t,D.j,D.s,D.b,D.c,D.v,D.u,D.cov,swapS D.order,D.two,D.one⟩

def Hinge.turn (D : Hinge) : Hinge :=
  ⟨D.L,D.s,D.j,D.t,D.a,D.b,D.c,D.u,D.v,D.cov,swapT D.order,
    D.one.swap,D.two.swap⟩

theorem Hinge.quiet (D : Hinge) (m : D.L.length=78)
    (i : I) (p : D.s≠i) (q : D.a≠i) : ¬Ready D.L i :=
  fun f => no_triple D.cov m D.order.2.2.1 p q (marked_one D.one) (marked_one D.two) f

theorem Hinge.off (D : Hinge) (m : D.L.length=78) :
    126≤depth D.L D.t ∧ 126≤depth D.L D.j ∧
    126≤depth D.L D.b ∧ 126≤depth D.L D.c := by
  obtain ⟨st,sj,_,sb,sc,_,ta,_,_,ja,_,_,ab,ac,_⟩ := D.order
  exact ⟨quiet_depth D.cov (D.quiet m _ st ta.symm),
    quiet_depth D.cov (D.quiet m _ sj ja.symm),
    quiet_depth D.cov (D.quiet m _ sb ab),
    quiet_depth D.cov (D.quiet m _ sc ac)⟩

end Ternary.Prionbird
