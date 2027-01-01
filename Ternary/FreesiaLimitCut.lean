import Ternary.FreesiaLimitUniform

/-! The remaining cost under a sparse high-window assumption. -/
namespace Ternary.FreesiaLimit
open Cycle Lift
set_option maxHeartbeats 17490000
set_option maxRecDepth 17496

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
open FreesiaIndex
def multiplier (r u : Nat) :=
  FreesiaRank.factor r 2 * (Dotterel.fee (2*r)+4^(2*r)*u)

theorem limited {u : Nat} (hm : 0<M) (hs : d*H≤u*M)
    (e : d*M*(5*4^d)^exponent r ≤
      (FreesiaIndex.weight r*d*M)^exponent r * (FreesiaRank.factor r 2 * budgetAt (2*r) d M H)) :
    d*(5*4^d)^exponent r ≤ (FreesiaIndex.weight r*d*M)^exponent r * multiplier r u := by
  have b : budgetAt (2*r) d M H ≤ (Dotterel.fee (2*r)+4^(2*r)*u)*M := by
    unfold budgetAt
    rw [Nat.add_mul,Nat.mul_assoc (4^(2*r))]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hs)
  apply Nat.le_of_mul_le_mul_right _ hm
  unfold multiplier
  exact calc
    _ = d*M*(5*4^d)^exponent r := by ac_rfl
    _ ≤ _ := e
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (FreesiaRank.factor r 2) b)
    _ = _ := by ac_rfl

end Ternary.FreesiaLimit
