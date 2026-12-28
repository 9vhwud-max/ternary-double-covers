import Ternary.PartridgePrice

/-! At least 170 per front axis. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem any54 (h : Double L) (e : Six s t j a b c) (v : Letter) :
    54≤cutFee L s v (restPrice s t j) := by
  have ⟨_,_,sa,sb,sc,_⟩ := e
  have g := Nat.add_le_add (Nat.add_le_add (Palmchat.remaining h v sa)
      (Palmchat.remaining h v sb)) (Palmchat.remaining h v sc)
  unfold cutFee at g
  rw [← total_plus,← total_plus] at g
  apply Nat.le_trans g
  apply Nat.le_of_eq
  unfold cutFee
  apply Sora.same; intro x _
  rw [← Nat.mul_add,← Nat.mul_add,restPrice,back_eq e x,to_three]

def rowPay (D : Nest) :=
  total D.L (fun x => (1+bit x D.s)*restPrice D.s D.t D.j x)

theorem one170 (D : Nest) : 170≤rowPay D := by
  obtain ⟨i,j,p,q,r⟩ := Sora.other D.u
  let f (v : Letter) := cutFee D.L D.s v (restPrice D.s D.t D.j)
  have g : rowPay D=sum3 f := by
    unfold rowPay f cutFee
    rw [Sora.sum3tot]
    apply Sora.same; intro x _
    change (1+bit x D.s)*_ = sum3 (fun y => ht x D.s y*_)
    rw [Kestrel.sum_right,hit_sum]
  rw [g,Sora.perm3 _ p q r]
  have : f D.u=62 := rest62 D.one
  have : 54≤f i := any54 D.cov D.order i
  have : 54≤f j := any54 D.cov D.order j
  omega

end Ternary.Partridge
