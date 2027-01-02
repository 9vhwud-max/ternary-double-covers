import Ternary.PulsatillaLiftedCap

/-! Comparing the weighted and ordinary reserves. -/
namespace Ternary.PulsatillaLifted
open Cycle Lift
set_option maxHeartbeats 24210000
set_option maxRecDepth 24216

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
open PulsatillaOffset
open PulsatillaGap
open PulsatillaCredit
open PulsatillaScore
theorem compare (h : Capped L e k) :
    reservoir L e≤2^k*MaskCorner.reserve L e := by
  change total L _≤2^k*total L _
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    rw [total_cons,total_cons,Nat.mul_add]
    exact Nat.add_le_add (cap_one h (List.mem_cons_self ..))
      (ih fun a p => h a (List.mem_cons_of_mem _ p))

end Ternary.PulsatillaLifted
