import Ternary.PulsatillaTiltIdentity

/-! An exact formula at offset two. -/
namespace Ternary.PulsatillaTilt
open Cycle Lift
set_option maxHeartbeats 24130000
set_option maxRecDepth 24136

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
open PulsatillaLift
open PulsatillaFuse
open PulsatillaToken
open PulsatillaChoose
open PulsatillaDirection
open PulsatillaQuery
open PulsatillaCut
open PulsatillaMatch
open PulsatillaBase
open PulsatillaStrict
open PulsatillaBalance
open PulsatillaSeat
open PulsatillaHits
open PulsatillaRisk
def price (e : Colors d) (b : Box d) :=
  fuel e b * ((pairs b+1)*(room e b+4)+2*pairs b)

theorem exact_price (e : Colors d) (b : Box d) : 2*outer 2 e b=price e b :=
  exact_outer 2 e b

end Ternary.PulsatillaTilt
