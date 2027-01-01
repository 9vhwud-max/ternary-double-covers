import Ternary.FreesiaRankDiscount

/-! State the induction uniformly over all palettes of a given type. -/
namespace Ternary.FreesiaTail
open Cycle Lift
set_option maxHeartbeats 17280000
set_option maxRecDepth 17286

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
def Estimate (X : List α) (k : Nat) (β : Type) :=
  ∀ (P : List α → Prop) (C : List β) (f : InkAt α β), Coloured C f →
    X.length^(2*k) * amount X k P ^ rank k C.length ≤
    (X.length^k)^(rank k C.length) * (factor k C.length * cubes X k P f)

def loss (k c q : Nat) := tax k c q ^ rank k (c^q) * factor k (c^q)

theorem raise_cost {U V Y Z F G H T B e : Nat} (h : U ≤ T*V)
    (a : Y*V^e≤B^e*(F*G)) (g : G≤H) (z : Z=T^e*F) :
    Y*U^e≤B^e*(Z*H) := by
  have v := Nat.pow_le_pow_left h e
  rw [Nat.mul_pow] at v
  exact calc
    _ ≤ Y*(T^e*V^e) := Nat.mul_le_mul_left _ v
    _ = T^e*(Y*V^e) := by ac_rfl
    _ ≤ T^e*(B^e*(F*G)) := Nat.mul_le_mul_left _ a
    _ ≤ T^e*(B^e*(F*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ g))
    _ = _ := by rw [z]; ac_rfl

end Ternary.FreesiaTail
