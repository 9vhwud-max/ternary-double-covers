import Ternary.PrionbirdFlags

/-! Marked-plane multiplicities and the cost of the two other letters. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def Hinge.Z (D : Hinge) (k : Nat) := cutFee D.L D.s D.u (rk D.s D.t D.j k)
def Hinge.Z3 (D : Hinge) := cutFee D.L D.s D.u (atRank D.s (fun k => Kestrel.mark k 3))
def Hinge.shared (D : Hinge) := cutFee D.L D.s D.u (pointsAt D.s D.t D.j D.a D.v)
def Hinge.restCost (D : Hinge) (F : Nat → Nat) :=
  total D.L (fun x => Puffbird.rest D.s D.u x*atRank D.s F x)

theorem Hinge.rear (D : Hinge) :
    D.Z 0=12 ∧ D.Z 1=3 ∧ D.Z 2=4 ∧ D.Z3=4 := by
  obtain ⟨a,b,c,f⟩ := D.one
  have w (n : Nat) : D.Z n=Violet.seven (fun a b c _ _ => Kestrel.mark (a+b+c) n) := by
    simp only [Z,cutFee,rk,J_back f]
    exact f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) n)
  unfold Z3
  rw [w,w,w,at_minimum D.cov f.minimum]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Hinge.four (D : Hinge) : D.shared=4 :=
  four_per_letter D.cov D.one D.order D.v

theorem Hinge.restLow (D : Hinge) : 180≤D.restCost low5 ∧ 2244≤D.restCost Avocet.fee := by
  obtain ⟨v,w,a,b,c⟩ := Sora.other D.u
  have g (F : Nat → Nat) (d : Nat) (p : ∀ L : List (Box 5),
      Double L → d≤total L (fun x => F (pairs x))) :
      d+d≤D.restCost F := by
    unfold restCost
    rw [rest_total D.L D.s a b c,by_rank,by_rank]
    exact Nat.add_le_add (p _ (restrict_double D.cov _ _)) (p _ (restrict_double D.cov _ _))
  exact ⟨g low5 90 low5_price,g Avocet.fee 1122 Avocet.base.valid⟩

end Ternary.Prionbird
