import Ternary.PulsatillaLiftCell

/-! Separating the first eligibility condition. -/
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
theorem vector (e : Colors (d+1)) (u : Bits (d+1)) (b : Box (d+1)) :
    Eligible e u b ↔ allowed (e 0) (u 0) b.1 ∧ Eligible (cut e) (cut u) b.2 := by
  constructor
  · intro f
    exact ⟨by simpa only [Waterjay.first] using f 0,
      fun i => by simpa only [cut,Waterjay.next] using f i.succ⟩
  rintro ⟨a,h⟩ i
  cases i using Fin.cases with
  | zero => simpa only [Waterjay.first] using a
  | succ i => simpa only [cut,Waterjay.next] using h i

end Ternary.PulsatillaLift
