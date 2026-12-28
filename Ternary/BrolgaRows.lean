import Ternary.BrolgaHoles

/-! Exact rear counts on each of the three lines. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Nest.row (D : Nest) (k : Nat) (n : 0<k) :
    sum3 (Kestrel.count D.L D.s D.t D.j k D.u D.v) =
      D.along k+Kestrel.mark 3 k * 6 := by
  let F := fun r => Kestrel.mark r k
  have v : F 0=0 := by simp [F,Kestrel.mark,Nat.ne_of_lt n]
  have e : Puffbird.half F=F := by
    funext r; unfold Puffbird.half; split
    · subst r; rw [v]
    rfl
  have x := line_bill D.one D.order D.v (F:=F) (by rw [v])
  rw [row_six D.cov D.one D.order,e] at x
  exact x

theorem Nest.along_eq (D : Nest) :
    D.along 1=3*D.bend ∧ D.along 2=4*D.bend ∧
    D.along 3+2*D.bend=12 := by
  have x := D.row 1 (by decide)
  have y := D.row 2 (by decide)
  have z := D.row 3 (by decide)
  have a := alternative D.cov D.one D.v 0
  have b := alternative D.cov D.one D.v 1
  have c := alternative D.cov D.one D.v 2
  have := high_count D.cov D.one D.order D.v 0
  have := high_count D.cov D.one D.order D.v 1
  have := high_count D.cov D.one D.order D.v 2
  simp only [sum3,Kestrel.mark,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    ite_false,ite_true] at x y z
  unfold bend sum3
  omega

end Ternary.Brolga
