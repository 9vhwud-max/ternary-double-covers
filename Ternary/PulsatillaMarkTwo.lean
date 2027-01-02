import Ternary.PulsatillaMarkSum

/-! Every subset of coordinates needs two actual occurrences. -/
namespace Ternary.PulsatillaMark
open Cycle Lift
set_option maxHeartbeats 23980000
set_option maxRecDepth 23986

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
theorem two (h : Double L) (e : Colors d) (u : Bits d) :
    2≤total L (ticket e u) := by
  have a := demand h e u false
  have b := demand h e u true
  have t := PulsatillaMark.sum L e u
  omega

end Ternary.PulsatillaMark
