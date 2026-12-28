import Ternary.KingbirdProfile

/-! Twenty distinct occurrences with both J flags and at most one marked-axis flag. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- An exact triple, with the rank requirement built into the indicator. -/
def pin (s t j : I) (x : Box 6) :=
  if pairs x=3 ∧ bit x s=1 ∧ bit x t=1 ∧ bit x j=1 then 1 else 0

def tri (L : List (Box 6)) (s t j : I) := total L (pin s t j)

set_option synthInstance.maxSize 8192 in
theorem common_test : ∀ (S T J A B C U V : Fin 2),
    allowed T J U (A.val+B.val+C.val) → allowed T J V (S.val+B.val+C.val) →
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let p := if k=2 ∧ T.val=1 ∧ J.val=1 then 1 else 0
    let z := fun (y : Fin 2) => if k=3 ∧ y.val=1 ∧ T.val=1 ∧ J.val=1 then 1 else 0
    let h := U.val*(V.val*Kestrel.mark (A.val+B.val+C.val) 0)
    h≤p ∧ marks S A B C U V 0≤p+z S+z A+h := by
  unfold Prionbird.allowed
  decide +kernel

theorem common_box (D : Hinge) {x : Box 6} (p : x∈D.L) :
    let z := ht x D.s D.u * pointsAt D.s D.t D.j D.a D.v x
    let y := bothAt D.t D.j 2 x
    z≤y ∧ ht x D.s D.u*rk D.s D.t D.j 0 x + ht x D.a D.v*rk D.a D.t D.j 0 x ≤
      y+pin D.s D.t D.j x+pin D.a D.t D.j x+z := by
  have b (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have d (i : I) (y : Letter) : ht x i y<2 := by have := hit_cases x i y; omega
  simp only [pointsAt,rk,back_eq D.order,back_eq (swapS D.order),
    bothAt,pin,D.order.mass x]
  exact common_test ⟨_,b D.s⟩ ⟨_,b D.t⟩ ⟨_,b D.j⟩
    ⟨_,b D.a⟩ ⟨_,b D.b⟩ ⟨_,b D.c⟩ ⟨_,d D.s D.u⟩ ⟨_,d D.a D.v⟩
    (D.allow_hit p) (D.rev.allow_hit p)

theorem common_count (D : Hinge) :
    4≤Xij D.L D.t D.j ∧
    20≤Xij D.L D.t D.j+tri D.L D.s D.t D.j+tri D.L D.a D.t D.j := by
  obtain ⟨_,_,_,_,_,tj,_⟩ := D.order
  rw [← edge_eq D.L tj]
  have l : D.shared≤Thornbill.edge D.L D.t D.j 2 :=
    by apply total_le; intro x p; exact (common_box D p).1
  have q : D.Z 0+D.rev.Z 0≤Thornbill.edge D.L D.t D.j 2+
      tri D.L D.s D.t D.j+tri D.L D.a D.t D.j+D.shared := by
    simp only [Hinge.Z,Hinge.rev,Hinge.shared,cutFee,Thornbill.edge,tri,←total_plus]
    apply total_le; intro x p; exact (common_box D p).2
  have := D.four; have := D.rear; have := D.rev.rear
  omega

end Ternary.Kingbird
