import Ternary.PulsatillaDirectionDirection

/-! An affine price for the selected bits. -/
namespace Ternary.PulsatillaQuery
open Cycle Lift
set_option maxHeartbeats 24040000
set_option maxRecDepth 24046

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
def weight (t : Nat) : {d : Nat} → Bits d → Nat
  | 0,_ => t
  | _+1,u => weight (if u 0 then t+1 else t) (cut u)

theorem weight_grow (t : Nat) (j : Bool) (u : Bits d) :
    weight t (grow j u)=weight (if j then t+1 else t) u := by
  have r : cut (grow j u)=u := funext (Marshjay.tail _ _)
  rw [weight,Marshjay.start,r]

end Ternary.PulsatillaQuery
