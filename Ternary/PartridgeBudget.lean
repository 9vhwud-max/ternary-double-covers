import Ternary.PartridgeDegrees

/-! Sum the low-rank price and cap the high ranks. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem low810 (D : Nest) :
    810≤total D.L (fun x => lowR (pairs x) (D.r x)) := by
  have e := Nat.add_le_add (Nat.add_le_add (centre_rate D.cov D.a)
    (centre_rate D.cov D.b)) (centre_rate D.cov D.c)
  apply Nat.le_trans e; apply Nat.le_of_eq
  unfold centreCost
  rw [← total_plus,← total_plus]
  apply Sora.same; intro x _
  change (1+bit x D.a)*low5 (pairs x-bit x D.a)+
    (1+bit x D.b)*low5 (pairs x-bit x D.b)+
    (1+bit x D.c)*low5 (pairs x-bit x D.c)=
    lowR (pairs x) (back D.s D.t D.j x)
  rw [back_eq D.order x]
  rcases flag_alt x D.a with p|p <;> rcases flag_alt x D.b with q|q <;>
    rcases flag_alt x D.c with z|z <;>
    simp [lowR,p,q,z] <;> omega

theorem cap329 (D : Nest) (m : D.L.length=78) :
    total D.L (fun x => cap6 (pairs x))≤329 := by
  have y := (Chough.limit D.cov).1
  unfold Chough.account Skylark.W at y
  rw [total_plus,total_const] at y
  have t : total D.L (fun x => cap6 (pairs x)) =
      total D.L pairs + C D.L 5+4*C D.L 6 := by
    unfold C
    rw [← total_scale,← total_plus,← total_plus]
    apply Sora.same; intro x _
    unfold cap6; split <;> split <;> rfl
  omega

end Ternary.Partridge
