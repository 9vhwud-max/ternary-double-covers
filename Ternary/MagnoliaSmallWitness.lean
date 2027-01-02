import Ternary.MagnoliaSmallCancel

/-! Positive total mass forces an index attaining this frequency. -/
namespace Ternary.MagnoliaSmall
open Cycle Lift
set_option maxHeartbeats 20380000
set_option maxRecDepth 20386

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover
open MagnoliaSpread
variable {K i j t u : Nat}
open MagnoliaTrunk
open MagnoliaDensities
open MagnoliaInterval
open MagnoliaRounding
open MagnoliaCompact
open MagnoliaBounds
open MagnoliaMaximum

theorem witness (h : Double L) (hd : 0<d) (len : mass L≤A*above L b) :
    ∃ i, i<width b A ∧ above L b≤width b A*freq L b (width b A) i := by
  have e := peak_bound h len
  have p : 0<best L b (width b A) := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at e
    exact Nat.not_lt_of_ge (Nat.le_trans len
      (show A*above L b ≤ 0 by simpa using Nat.mul_le_mul_left A e)) (mass_positive h hd)
  obtain ⟨i,hi,z⟩ := peak_witness (X:=List.range (width b A))
    (freq L b (width b A)) p
  exact ⟨i,List.mem_range.mp hi,Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.le_of_eq z))⟩

end Ternary.MagnoliaSmall
