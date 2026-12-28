import Ternary.SolitaireTriple

/-! Three transverse minima with a common front. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Three actual minimum planes. Their rear orders need not agree. -/
structure Nest where
  L : List (Box 6)
  s : I
  t : I
  j : I
  a : I
  b : I
  c : I
  u : Letter
  v : Letter
  w : Letter
  cov : Double L
  order : Six s t j a b c
  one : Slot L true s t j u
  two : Slot L true t j s v
  three : Slot L true j s t w

theorem spin (z : Six s t j a b c) : Six t j s a b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,r⟩ := z
  refine ⟨tj,st.symm,ta,tb,tc,sj.symm,ja,jb,jc,sa,sb,sc,ab,ac,bc,?_⟩
  intro i; rcases r i with p|p|p|p|p|p <;> simp [p]

def Nest.next (D : Nest) : Nest :=
  ⟨D.L,D.t,D.j,D.s,D.a,D.b,D.c,D.v,D.w,D.u,D.cov,spin D.order,D.two,D.three,D.one⟩

def Nest.q (D : Nest) : Weight := front D.s D.t D.j
def Nest.r (D : Nest) : Weight := back D.s D.t D.j
def Nest.hits (D : Nest) : Weight :=
  fun x => ht x D.s D.u+ht x D.t D.v+ht x D.j D.w

theorem Nest.rot (D : Nest) (x : Box 6) : D.next.r x=D.r x := by
  change back D.t D.j D.s x=back D.s D.t D.j x
  simp only [back,front]
  omega

theorem Nest.mass (D : Nest) (x : Box 6) : D.q x+D.r x=pairs x := by
  unfold q r
  rw [back_eq D.order x,D.order.mass x]
  unfold front
  omega

end Ternary.Brolga
