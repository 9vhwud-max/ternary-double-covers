import Ternary.MagnoliaCompactBalance

/-! Pay a window shortfall at the unique matching even level. -/
namespace Ternary.MagnoliaCompact
open Cycle Lift
set_option maxHeartbeats 20350000
set_option maxRecDepth 20356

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

theorem window_pay (h : Double L) (b K : Nat) (v : Window d) :
    price b K*overAt L b v+rest L b K v ≤
    countAt L v+triangle K (fun i => slot L b K i v) := by
  unfold rest
  by_cases e : b<countAt L v
  · rw [overAt,yes e,Nat.mul_one]
    by_cases u : countAt L v<price b K
    · obtain ⟨i,hi,z,g⟩ := pinpoint (n:=countAt L v) (even_units h v) e u
      have f := at_le (fun j => slot L b K j v) hi
      rw [slot,yes z,Nat.mul_one] at f
      unfold price at *
      omega
    omega
  rw [overAt,no e,Nat.mul_zero]
  omega

end Ternary.MagnoliaCompact
