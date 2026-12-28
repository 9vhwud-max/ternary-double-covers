import Ternary.MotacillaProjection

/-! Each changed centre places demands on different edges. -/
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
theorem Field.pair_ab (D : Field true) : 4≤D.pay (projPair .A .B) :=
  D.first_pair ▸ D.one D.u (projPair .A .B)

theorem Field.pair_bc (D : Field true) : 4≤D.pay (projPair .B .C) := by
  have z : D.localPay D.v (projPair .B .C)=4 :=
    D.snd.cost (fun b c a t j => if a+b+c+t+j=2 ∧ b=1 ∧ c=1 then 1 else 0)
  exact z ▸ D.one D.v (projPair .B .C)

theorem Field.lineBound (D : Field δ₀) (i : Pos) :
    D.pay (projLine i)≤nPair D.L (D.axisAt i) 1+D.pay (joint6 .S i 2) := by
  rw [← D.deg]
  unfold pay
  rw [← total_plus]
  apply total_le; intro x _
  have e : (D.word x).size=(D.word x).S+(D.word x).child := by
    unfold Row6.size Row6.child; omega
  have b : (D.word x).S≤1 := Kestrel.bits x D.s
  unfold projLine deg6 joint6
  change _≤_+(if (D.word x).size=2 ∧ (D.word x).S=1 ∧ (D.word x).flag i=1 then 1 else 0)
  split <;> split <;> split <;> omega

theorem Field.c_line (D : Field δ₀) :
    3≤nPair D.L D.c 1+D.pay (joint6 .S .C 2) := by
  have z : D.localPay D.u (projLine .C)=3 :=
    D.fst.cost (fun a b c t j => if a+b+c+t+j=1 ∧ c=1 then 1 else 0)
  rw [← z]
  exact Nat.le_trans (D.one _ _) (D.lineBound .C)

theorem Field.a_line (D : Field true) :
    3≤nPair D.L D.a 1+D.pay (joint6 .S .A 2) := by
  have z : D.localPay D.v (projLine .A)=3 :=
    D.snd.cost (fun b c a t j => if a+b+c+t+j=1 ∧ a=1 then 1 else 0)
  rw [← z]
  exact Nat.le_trans (D.one _ _) (D.lineBound .A)

end Ternary.Motacilla
