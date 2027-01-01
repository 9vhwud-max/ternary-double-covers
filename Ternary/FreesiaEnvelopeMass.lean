import Ternary.FreesiaTailCostIsolate

/-! Convert the length cap back into the marked mass. -/
namespace Ternary.FreesiaEnvelope
open Cycle Lift
set_option maxHeartbeats 17530000
set_option maxRecDepth 17536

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
open FreesiaExact
open FreesiaGain
open FreesiaTailCost
theorem at_scale {a : Nat} (h : Double L) (hd : 0<d) (hr : 0<r)
    (length : d*L.length ≤ a*2^d) :
    5^exponent r*d*mass L ≤ tariff r a * budgetAt (2*r) d (mass L) (tailCount L r) := by
  have hm : mass L=2^d*L.length := pure_count L
  have m : d*mass L ≤ a*4^d := by
    have e := Nat.mul_le_mul_left (2^d) length
    have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
    rw [hm,h4]
    exact calc
      _ = 2^d*(d*L.length) := by ac_rfl
      _ ≤ _ := e
      _ = _ := by ac_rfl
  exact ratio (Nat.pow_pos (by decide)) m (FreesiaLimit.uniform h hd hr)

end Ternary.FreesiaEnvelope
