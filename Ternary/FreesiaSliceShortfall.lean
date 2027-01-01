import Ternary.FreesiaGateTotal

/-! Separate the full high-window payment from the lower-tail moment. -/
namespace Ternary.FreesiaSlice
open Cycle Lift
set_option maxHeartbeats 17440000
set_option maxRecDepth 17446

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
open FreesiaSpread
open FreesiaGate
def gap (d M H : Nat) := 6*4^d - (3*M+2*d*H)

theorem gap_le (h : Double L) (hr : 0<r) :
    gap d (mass L) (tailCount L r) ≤ (2^r-2)*Brant.tally (spreadAt L) := by
  have e := total_clamp h hr
  unfold gap
  omega

theorem low_power {A B M S U F : Nat} (s : S≤B*A)
    (p : M*A^r≤M^r*U) (w : U≤4^r*F) :
    M*S^r≤(4*B*M)^r*F := by
  have e := Nat.mul_le_mul_left M (Nat.pow_le_pow_left s r)
  rw [Nat.mul_pow] at e
  exact calc
    _ ≤ _ := e
    _ = B^r*(M*A^r) := by ac_rfl
    _ ≤ B^r*(M^r*(4^r*F)) := Nat.mul_le_mul_left _
      (Nat.le_trans p (Nat.mul_le_mul_left _ w))
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl

end Ternary.FreesiaSlice
