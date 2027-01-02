import Ternary.PulsatillaLiftVector

/-! The number of selected pair coordinates. -/
namespace Ternary.PulsatillaFuse
open Cycle Lift
set_option maxHeartbeats 24000000
set_option maxRecDepth 24006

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
def marked (j : Bool) (s : Side) := if j then isPair s else 0

def steps (u : Bits d) (b : Box d) : Nat :=
  sumI (fun i => marked (u i) (Waterjay.coord b i))

theorem edges (u : Bits (d+1)) (b : Box (d+1)) :
    steps u b=marked (u 0) b.1+steps (cut u) b.2 := by
  unfold steps
  simp only [sumI,Waterjay.first,Waterjay.next,cut]

end Ternary.PulsatillaFuse
