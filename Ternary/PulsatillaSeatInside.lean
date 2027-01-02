import Ternary.PulsatillaBalanceScale

/-! The toll on direct selections. -/
namespace Ternary.PulsatillaSeat
open Cycle Lift
set_option maxHeartbeats 24100000
set_option maxRecDepth 24106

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
def inside (t : Nat) (e : Colors d) (b : Box d) :=
  toll t (fun u => (votes e u b).1)

def outer (t : Nat) (e : Colors d) (b : Box d) :=
  toll t (fun u => (votes e u b).2)

theorem direct (t : Nat) (e : Colors (d+1)) (b : Box (d+1)) :
    inside t e b =
      straight (e 0) false b.1*inside t (cut e) b.2+
      straight (e 0) true b.1*inside (t+1) (cut e) b.2 := by
  unfold inside
  rw [PulsatillaCut.split]
  simp only [grow_votes,seed,scale]

end Ternary.PulsatillaSeat
