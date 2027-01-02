import Ternary.PulsatillaGaugeDemand

/-! Direct and extra one-coordinate transitions. -/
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
def straight (v : Fin 3) (j : Bool) : Side → Nat
  | .one a => if j || a==v then 1 else 0
  | .omitOne a => if !j && a != v then 1 else 0

def spur (v : Fin 3) (j : Bool) : Side → Nat
  | .one _ => 0
  | .omitOne a => if j && a != v then 1 else 0

theorem rule (v : Fin 3) (j : Bool) (s : Side) :
    straight v j s+spur v j s≤1 := by
  cases s with
  | one a | omitOne a => revert v j a; decide

end Ternary.PulsatillaSmall
