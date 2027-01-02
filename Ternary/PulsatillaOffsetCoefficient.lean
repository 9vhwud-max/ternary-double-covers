import Ternary.PulsatillaUpperClose

/-! The linear price completed to a square. -/
namespace Ternary.PulsatillaOffset
open Cycle Lift
set_option maxHeartbeats 24170000
set_option maxRecDepth 24176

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
open PulsatillaTilt
open PulsatillaArea
open PulsatillaTally
open PulsatillaUpper
def cap (d : Nat) := (d+2)*(d+6)

theorem coefficient {r w p d : Nat} (h : r+w+2*p=2*d) :
    2*((p+1)*(r+4)+2*p)+dist (d+2) (2*p)^2+2*w*(p+1)=cap d := by
  have t := square (d+2) (2*p)
  have f := congrArg (fun n => 2*(p+1)*n) h
  unfold cap
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at t ⊢
  grind

end Ternary.PulsatillaOffset
