import Ternary.LantanaBoundWidths

/-! Define the exponent and coefficient without expanding the colour set in the recursion. -/
namespace Ternary.LantanaBound
open Cycle Lift
set_option maxHeartbeats 19810000
set_option maxRecDepth 19816

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord
open LantanaGrid
open LantanaFaces
open LantanaWalk
open LantanaExchange
open LantanaSplit
open LantanaSeat KolkwitziaPaid
open LantanaFamily

def power : List Nat → Nat
  | [] => 2
  | q::u => q*power u

def factor (c : Nat) : List Nat → Nat → Nat
  | [],_ => 1
  | q::u,g => FreesiaScale.cost q * (LantanaRecord.tax c g q ^ power u * factor c u (g*q))

theorem power_pos {u : List Nat} (e : enough c u g s) : 0<power u := by
  induction u generalizing g s with
  | nil => decide
  | cons q u ih =>
    have a := next e
    rw [power]
    exact Nat.mul_pos (by omega) (ih a.2)

theorem factor_pos {u : List Nat} (hc : 0<c) (e : enough c u g s) :
    0<factor c u g := by
  induction u generalizing g s with
  | nil => exact Nat.zero_lt_one
  | cons q u ih =>
    have a := next e
    rw [factor]
    exact Nat.mul_pos (FreesiaBound.cost_pos a.1)
      (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos hc))) (ih a.2))

end Ternary.LantanaBound
