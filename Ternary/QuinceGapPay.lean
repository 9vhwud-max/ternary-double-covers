import Ternary.QuinceGapLarge

/-! The quadratic penalty dominates each top ticket. -/
namespace Ternary.QuinceGap
open Cycle Lift
set_option maxHeartbeats 24420000
set_option maxRecDepth 24426

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
open QuinceVertex
open QuinceOrdinary
open QuinceCount
open QuinceTrace
open QuinceWeight
open QuinceMissing
open QuinceCopies
open QuincePair
open QuinceInclude
open QuinceCounts
open QuinceBalance
open QuinceWide
open QuinceSlack
open QuinceSupply
open QuinceDebt
open QuinceExchange
open PulsatillaMark (ticket)
open PulsatillaUpper (dist)
open QuinceEven
open QuinceDefect
theorem pay (e : Colors d) (b : Box d) :
    d^2*ticket e (top d) b ≤ fuel e b*PulsatillaOffset.error e b := by
  have a : ticket e (top d) b≤1 := PulsatillaIntro.bound _ _ _
  by_cases z : ticket e (top d) b=1
  · obtain ⟨f,t⟩ := small z
    rw [z,Nat.mul_one]
    exact Nat.le_trans (large f) (Nat.le_mul_of_pos_left _ t)
  have g : ticket e (top d) b=0 := by omega
  simp only [g,Nat.mul_zero,Nat.zero_le]

end Ternary.QuinceGap
