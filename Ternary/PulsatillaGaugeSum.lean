import Ternary.PulsatillaOddLaws

/-! A triangle inequality retaining repeated occurrences. -/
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
theorem list (X : List α) (f : α → Nat) :
    fare (total X f)≤total X (fun x => fare (f x)) := by
  induction X with
  | nil => exact Nat.le_refl 0
  | cons a X ih =>
    simp only [total_cons]
    exact Nat.le_trans (PulsatillaOdd.sub _ _) (Nat.add_le_add_left ih _)

end Ternary.PulsatillaGauge
