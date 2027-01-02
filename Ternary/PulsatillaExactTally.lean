import Ternary.PulsatillaExactConstant

/-! Every query on a double cover is two modulo four. -/
namespace Ternary.PulsatillaExact
open Cycle Lift
set_option maxHeartbeats 23910000
set_option maxRecDepth 23916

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
theorem tally_mod (h : Double L) (e : Colors d) (u : Bits d) (o : Bool) :
    total L (scan o e u)%4=2 := by
  rw [←combine,show tally L=fun _ => 2 from funext h]
  exact constant o e u 2

end Ternary.PulsatillaExact
