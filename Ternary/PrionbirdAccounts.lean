import Ternary.PrionbirdCuts

/-! Sum both prices over the parent list without changing the witnesses. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Hinge.account1 (D : Hinge) :
    let L := D.L
    1648*total L pairs+600*total L (fun x => pointLine (pairs x))+
    728*(D.Z 1+D.rev.Z 1)+312*(D.Z 2+D.rev.Z 2)+1336*(D.Z 0+D.rev.Z 0)+
    32*(centreCost L D.b+centreCost L D.c)+
    55*(Kinglet.stripe L D.t D.j D.b+Kinglet.stripe L D.t D.j D.c)+
    52*(D.restCost low5+D.rev.restCost low5) ≤
    6592*L.length+640*D.shared+1648*(C L 5+2*C L 6) := by
  dsimp only
  rw [← total_const D.L 6592]
  simp only [Z,shared,restCost,rev,centreCost,Kinglet.stripe,cutPL,cutFee,C,
    ← total_scale,← total_plus]
  apply total_le; intro x p
  simp only [pointsAt,rk,back_eq D.order,back_eq (swapS D.order)]
  exact (D.per_box p).1

theorem Hinge.account2 (D : Hinge) :
    let L := D.L
    116*total L (fun x => 2^pairs x)+320*total L pairs+
    200*total L (fun x => pointLine (pairs x))+
    598*(D.Z 1+D.rev.Z 1)+372*(D.Z 2+D.rev.Z 2)+
    120*(D.Z3+D.rev.Z3)+996*(D.Z 0+D.rev.Z 0)+
    240*(jSum L D.t D.j+(nGap L D.t 5+nGap L D.j 5))+
    5*(centrePay L D.b+centrePay L D.c)+
    33*(Kinglet.stripe L D.t D.j D.b+Kinglet.stripe L D.t D.j D.c)+
    12*(D.restCost low5+D.rev.restCost low5)+
    5*(D.restCost Avocet.fee+D.rev.restCost Avocet.fee)+1056*C L 6 ≤
    4096*L.length+608*D.shared+1696*(C L 5+4*C L 6) := by
  dsimp only
  rw [← total_const D.L 4096]
  simp only [Z,Z3,shared,restCost,rev,jSum,Goldfinch.S,nGap,centrePay,
    Kinglet.stripe,cutPL,cutFee,C,← total_scale,← total_plus]
  apply total_le; intro x p
  simp only [pointsAt,rk,back_eq D.order,back_eq (swapS D.order)]
  exact (D.per_box p).2

end Ternary.Prionbird
