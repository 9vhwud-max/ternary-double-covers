import Ternary.FreesiaLimitCut

/-! Remove the common exponential factor. -/
namespace Ternary.FreesiaExact
open Cycle Lift
set_option maxHeartbeats 17500000
set_option maxRecDepth 17506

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
open FreesiaLimit
theorem rescale {m : Nat} (h : d*(5*4^d)^p≤(B*d*(2^d*m))^p*Z) :
    d*(5*2^d)^p≤(B*d*m)^p*Z := by
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  rw [h4,show 5*(2^d*2^d)=2^d*(5*2^d) by ac_rfl,
    show B*d*(2^d*m)=2^d*(B*d*m) by ac_rfl,
    Nat.mul_pow (2^d),Nat.mul_pow (2^d)] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^p from Nat.pow_pos (Nat.pow_pos (by decide)))
  exact calc
    _ = d*((2^d)^p*(5*2^d)^p) := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl

theorem sparse {u : Nat} (h : Double L) (hd : 0<d) (hr : 0<r)
    (hs : d*tailCount L r ≤ u*mass L) :
    d*(5*2^d)^exponent r≤(FreesiaIndex.weight r*d*L.length)^exponent r * multiplier r u := by
  have e := limited (mass_positive h hd) hs (uniform h hd hr)
  have hm : mass L=2^d*L.length := pure_count L
  rw [hm] at e
  exact rescale e

end Ternary.FreesiaExact
