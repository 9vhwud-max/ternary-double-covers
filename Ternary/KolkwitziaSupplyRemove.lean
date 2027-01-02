import Ternary.KolkwitziaArrayDivide

/-! Cancel the exponential when the prefactor need not be the dimension. -/
namespace Ternary.KolkwitziaSupply
open Cycle Lift
set_option maxHeartbeats 19640000
set_option maxRecDepth 19646

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank
open KolkwitziaTower
open KolkwitziaReady
open KolkwitziaForce
open KolkwitziaArray

theorem remove {p m B Z : Nat} (h : n*(5*4^d)^p≤(B*d*(2^d*m))^p*Z) :
    n*(5*2^d)^p≤(B*d*m)^p*Z := by
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  rw [h4,show 5*(2^d*2^d)=2^d*(5*2^d) by ac_rfl,
    show B*d*(2^d*m)=2^d*(B*d*m) by ac_rfl,
    Nat.mul_pow (2^d),Nat.mul_pow (2^d)] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^p from Nat.pow_pos (Nat.pow_pos (by decide)))
  exact calc
    _ = n*((2^d)^p*(5*2^d)^p) := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl

end Ternary.KolkwitziaSupply
