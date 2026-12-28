import Ternary.BrolgaRows

/-! Inclusion-exclusion for the three actual minimum planes. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The union indicator and the number of hits truncated at two. -/
def seen (i r h : Nat) := if r=i ∧ 0<h then 1 else 0
def twice (i r h : Nat) := if r=i then h-Kestrel.mark h 3 else 0

def Nest.vis (D : Nest) (i : Nat) :=
  total D.L (fun x => seen i (D.r x) (D.hits x))
def Nest.limited (D : Nest) (i : Nat) :=
  total D.L (fun x => twice i (D.r x) (D.hits x))

theorem Nest.inclusion (D : Nest) (i : Nat) :
    D.vis i + D.along i + D.next.along i + D.next.next.along i =
      D.single i + D.next.single i + D.next.next.single i + D.common i := by
  let k (x : Box 6) := Kestrel.mark (D.r x) i
  change total D.L _ + total D.L _ + total D.L _ + total D.L _ =
    total D.L _ + total D.L _ + total D.L _ + total D.L _
  simp only [← total_plus]
  apply Sora.same; intro x _
  change seen i (D.r x) (D.hits x) +
      ht x D.s D.u*(ht x D.t D.v*k x) +
      ht x D.t D.v*(ht x D.j D.w*Kestrel.mark (D.next.r x) i) +
      ht x D.j D.w*(ht x D.s D.u*Kestrel.mark (D.next.next.r x) i) =
    ht x D.s D.u*k x+ht x D.t D.v*Kestrel.mark (D.next.r x) i+
      ht x D.j D.w*Kestrel.mark (D.next.next.r x) i+
      ht x D.s D.u*(ht x D.t D.v*(ht x D.j D.w*k x))
  rw [D.next.rot,D.rot]
  rcases hit_cases x D.s D.u with a|a <;> rcases hit_cases x D.t D.v with b|b <;>
    rcases hit_cases x D.j D.w with c|c <;> by_cases r : D.r x=i <;>
    simp [seen,hits,k,Kestrel.mark,a,b,c,r]

end Ternary.Brolga
