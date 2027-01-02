import Ternary.PulsatillaIntroState

/-! Each row casts at most one vote on a query. -/
namespace Ternary.PulsatillaIntro
open Cycle Lift
set_option maxHeartbeats 23960000
set_option maxRecDepth 23966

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
theorem bound (e : Colors d) (u : Bits d) (b : Box d) :
    (votes e u b).2≤1 := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih =>
    have f := ih (cut e) (cut u) b.2
    have g := Nat.le_trans (state _ _ _) f
    rw [votes,seed]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ f)
      (Nat.mul_le_mul_left _ g)) (by simpa only [Nat.mul_one] using rule (e 0) (u 0) b.1)

end Ternary.PulsatillaIntro
