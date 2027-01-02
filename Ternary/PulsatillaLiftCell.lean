import Ternary.PulsatillaMarkTwo

/-! Which selected letters leave a side eligible. -/
namespace Ternary.PulsatillaLift
open Cycle Lift
set_option maxHeartbeats 23990000
set_option maxRecDepth 23996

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
open PulsatillaSmall
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
def allowed (v : Fin 3) (j : Bool) : Side → Prop
  | .one a => a=v ∨ j=true
  | .omitOne a => a≠v

def Eligible (e : Colors d) (u : Bits d) (b : Box d) :=
  ∀ i, allowed (e i) (u i) (Waterjay.coord b i)

theorem cell (v : Fin 3) (j : Bool) (s : Side) :
    allowed v j s ↔ straight v j s+spur v j s=1 := by
  cases s with
  | one a | omitOne a => simp only [allowed]; revert v j a; decide

end Ternary.PulsatillaLift
