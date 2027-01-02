import Ternary.PulsatillaTokenRadius

/-! Converting one vote to a Boolean filter. -/
namespace Ternary.PulsatillaChoose
open Cycle Lift
set_option maxHeartbeats 24020000
set_option maxRecDepth 24026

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
def castVote (e : Colors d) (u : Bits d) (b : Box d) :=
  decide (ticket e u b=1)

theorem cast (e : Colors d) (u : Bits d) (b : Box d) :
    castVote e u b=true ↔ Eligible e u b ∧ steps u b≤1 := by
  exact ⟨fun a => (radius _ _ _).mp (of_decide_eq_true a),
    fun a => decide_eq_true ((radius _ _ _).mpr a)⟩

end Ternary.PulsatillaChoose
