import Ternary.PulsatillaGaugeSum

/-! Two units at either orientation of every query. -/
namespace Ternary.PulsatillaGauge
open Cycle Lift
set_option maxHeartbeats 23930000
set_option maxRecDepth 23936

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
theorem demand (h : Double L) (e : Colors d) (u : Bits d) (o : Bool) :
    2≤total L (fun b => fare (scan o e u b)) := by
  refine Nat.le_trans ?_ (list L (scan o e u))
  have a := tally_mod h e u o
  unfold fare
  split <;> omega

end Ternary.PulsatillaGauge
