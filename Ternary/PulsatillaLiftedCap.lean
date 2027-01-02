import Ternary.PulsatillaScoreUniform

/-! The largest allowed width on high occurrences only. -/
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
def Capped (L : List (Box d)) (e : Colors d) (k : Nat) :=
  ∀ b∈L, Upper e b → width e b≤k

theorem cap_one (h : Capped L e k) (z : b∈L) :
    fuel e b≤2^k*MaskCorner.high e b := by
  by_cases v : Upper e b
  · rw [PulsatillaStrict.high]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (h b z v))
  rw [(PulsatillaStrict.zero _ _).mpr v]
  exact Nat.zero_le _

end Ternary.PulsatillaLifted
