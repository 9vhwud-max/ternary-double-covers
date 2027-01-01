import Ternary.FreesiaTrimCount

/-! The full cost of the moment, without a second power loss. -/
namespace Ternary.FreesiaTrim
open Cycle Lift
set_option maxHeartbeats 17450000
set_option maxRecDepth 17456

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
theorem pay_power (hm : 0<M) (u : M*W^r ≤ (B*M)^r * F)
    (v : d*M*F^q ≤ M^q*(d^r)^q*Z) :
    d*M*W^(r*q) ≤ (B*d*M)^(r*q)*Z := by
  have e := Nat.pow_le_pow_left u q
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0<M^q from Nat.pow_pos hm)
  exact calc
    _ = d*M*(M^q*W^(r*q)) := by ac_rfl
    _ ≤ d*M*(((B*M)^r)^q*F^q) := Nat.mul_le_mul_left _ e
    _ = ((B*M)^r)^q*(d*M*F^q) := by ac_rfl
    _ ≤ ((B*M)^r)^q*(M^q*(d^r)^q*Z) := Nat.mul_le_mul_left _ v
    _ = _ := by rw [Nat.pow_mul]; simp only [Nat.mul_pow]; ac_rfl

end Ternary.FreesiaTrim
