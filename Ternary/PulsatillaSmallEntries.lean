import Ternary.PulsatillaSmallRule

/-! The two oriented side sums give three possible transitions. -/
namespace Ternary.PulsatillaSmall
open Cycle Lift
set_option maxHeartbeats 23940000
set_option maxRecDepth 23946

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
open PulsatillaGauge
def Mode (a b c t : Nat) : Prop :=
  (c=0 ∧ t=0 ∧ (a=0 ∨ a=4) ∧ (b=0 ∨ b=4)) ∨
  (c=1 ∧ t=0 ∧ (a=1 ∨ a=3) ∧ (b=1 ∨ b=3)) ∨
  (c=0 ∧ t=1 ∧ ((a=2 ∧ b=4) ∨ (a=4 ∧ b=2)))

theorem entries (v : Fin 3) (j : Bool) (s : Side) :
    Mode (localRead v j false s) (localRead v j true s) (straight v j s) (spur v j s) := by
  unfold Mode
  cases s with
  | one a | omitOne a => revert v j a; decide

end Ternary.PulsatillaSmall
