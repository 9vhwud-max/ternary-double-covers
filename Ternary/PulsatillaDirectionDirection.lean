import Ternary.PulsatillaDirectionRemainder

/-! The inner subcube count is always even. -/
namespace Ternary.PulsatillaDirection
open Cycle Lift
set_option maxHeartbeats 24030000
set_option maxRecDepth 24036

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
theorem direction (h : Double L) (e : Colors d) (u : Bits d) :
    total L (fun b => (votes e u b).1)%2=0 := by
  rw [←remainder]
  have a := tally_mod h e u false
  omega

end Ternary.PulsatillaDirection
