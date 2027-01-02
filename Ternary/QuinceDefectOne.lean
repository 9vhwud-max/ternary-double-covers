import Ternary.QuinceDefectAll

/-! A positive vote at the top has at most one pair. -/
namespace Ternary.QuinceDefect
open Cycle Lift
set_option maxHeartbeats 24410000
set_option maxRecDepth 24416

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
theorem small (h : ticket e (top d) b=1) :
    pairs b≤1 ∧ 1≤fuel e b := by
  have a := (PulsatillaToken.radius e (top d) b).mp h
  rw [all] at a
  refine ⟨a.2,?_⟩
  have u : PulsatillaBase.Upper e b := by
    intro i p
    have v := a.1 i
    have w : Amberwing.tag (Waterjay.coord b i)=e i := of_decide_eq_true p
    unfold Snowjay.form
    exact (PulsatillaBase.local_test _ _).mpr (by
      intro m
      rw [m] at v
      exact v rfl) w
  have f : fuel e b ≠ 0 := fun f => (PulsatillaStrict.zero e b).mp f u
  omega

end Ternary.QuinceDefect
