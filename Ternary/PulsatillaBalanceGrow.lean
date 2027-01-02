import Ternary.PulsatillaStrictZero

/-! Inserting a query bit in the two counters. -/
namespace Ternary.PulsatillaBalance
open Cycle Lift
set_option maxHeartbeats 24090000
set_option maxRecDepth 24096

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
theorem grow_votes (e : Colors (d+1)) (b : Box (d+1)) (j : Bool) (u : Bits d) :
    votes e (grow j u) b=
      seed (straight (e 0) j b.1) (spur (e 0) j b.1) (votes (cut e) u b.2) := by
  have g : cut (grow j u)=u := funext (Marshjay.tail _ _)
  rw [votes,Marshjay.start,g]

end Ternary.PulsatillaBalance
