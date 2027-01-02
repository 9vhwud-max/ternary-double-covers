import Ternary.PulsatillaSeatInside

/-! Adding one exceptional pair. -/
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
theorem near (t : Nat) (e : Colors (d+1)) (b : Box (d+1)) :
    outer t e b =
      straight (e 0) false b.1*outer t (cut e) b.2+
      (straight (e 0) true b.1*outer (t+1) (cut e) b.2+
       spur (e 0) true b.1*inside (t+1) (cut e) b.2) := by
  unfold outer inside
  rw [PulsatillaCut.split]
  have u : spur (e 0) false b.1=0 := by cases b.1 <;> simp [spur]
  simp only [grow_votes,seed,u,Nat.zero_mul,Nat.add_zero,PulsatillaCut.join,scale]

end Ternary.PulsatillaSeat
