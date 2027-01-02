import Ternary.PulsatillaTallyWeighted

/-! The square of an unsigned difference. -/
namespace Ternary.PulsatillaUpper
open Cycle Lift
set_option maxHeartbeats 24160000
set_option maxRecDepth 24166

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
def dist (a b : Nat) := a-b+(b-a)

theorem square (a b : Nat) :
    dist a b^2+2*a*b=a^2+b^2 := by
  unfold dist
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    grind
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  grind

end Ternary.PulsatillaUpper
