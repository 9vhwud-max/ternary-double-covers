import Ternary.PulsatillaMapMap

/-! Pairing two readings on the entire list. -/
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
def ticket (e : Colors d) (u : Bits d) (b : Box d) := (votes e u b).2

theorem sum (L : List (Box d)) (e : Colors d) (u : Bits d) :
    total L (fun b => fare (scan false e u b))+
      total L (fun b => fare (scan true e u b))=2*total L (ticket e u) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have z := paired e u b
    unfold ticket at *
    simp only [total_cons]
    omega

end Ternary.PulsatillaMark
