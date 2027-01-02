import Ternary.MagnoliaLedgerEstimate

/-! An elementary square dominates the three cost terms. -/
namespace Ternary.MagnoliaSquare
open Cycle Lift
set_option maxHeartbeats 20200000
set_option maxRecDepth 20206

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff
open MagnoliaFee
open MagnoliaPairs
open MagnoliaShare
open MagnoliaInvoice
open MagnoliaLedger

theorem absorb (hN : 0<N) (hE : 0<E) :
    2*N^2*E+2*E^2+12*N ≤ (4*N^2*E)^2 := by
  have e : E≤E^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hE
  have h : N≤(N^2)^2 := by
    have a : N≤N^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hN
    exact Nat.le_trans a (Nat.pow_le_pow_left a 2)
  have g : N^2≤(N^2)^2 := by
    rw [Nat.pow_two (N^2)]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
  have a := Nat.mul_le_mul g e
  have b := Nat.le_mul_of_pos_left (E^2) (show 0<(N^2)^2 from Nat.pow_pos (Nat.pow_pos hN))
  have c := Nat.le_trans h (Nat.le_mul_of_pos_right _ (show 0<E^2 from Nat.pow_pos hE))
  rw [Nat.mul_pow (4*N^2) E,Nat.mul_pow 4,Nat.mul_assoc 2 (N^2),Nat.mul_assoc (4^2)]
  omega

end Ternary.MagnoliaSquare
