import Ternary.FreesiaDemandSize

/-! The palette cost is positive on nonempty palettes. -/
namespace Ternary.FreesiaBound
open Cycle Lift
set_option maxHeartbeats 17470000
set_option maxRecDepth 17476

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
theorem cost_pos (hq : 2≤q) : 0<FreesiaScale.cost q := by
  cases q with
  | zero => contradiction
  | succ q =>
    rw [FreesiaScale.cost]
    omega

theorem factor_pos (k : Nat) {c : Nat} (hc : 0<c) :
    0<FreesiaRank.factor k c := by
  induction k generalizing c with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have ht : 0<tax k c (width k c) := by
      unfold tax
      split
      · decide
      exact Nat.pow_pos hc
    have hw : 2≤width k c := Nat.succ_le_succ (Nat.pow_pos hc)
    rw [FreesiaRank.factor]
    exact Nat.mul_pos (cost_pos hw) (Nat.mul_pos (Nat.pow_pos ht) (ih (Nat.pow_pos hc)))

end Ternary.FreesiaBound
