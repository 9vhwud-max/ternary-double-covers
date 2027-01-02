import Ternary.QuinceExchangeExcess

/-! The two accounts vanish at width one. -/
namespace Ternary.QuinceEven
open Cycle Lift
set_option maxHeartbeats 24400000
set_option maxRecDepth 24406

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
def AtMost (L : List (Box d)) (e : Colors d) (r : Nat) :=
  ∀ b∈L, size e b≤r

theorem thin_zero (h : AtMost L e 1) : extras L e=0 ∧ crosses L e=0 := by
  unfold extras crosses
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons b L ih =>
    obtain ⟨f,g⟩ := thin (k:=width e b) (l:=misses e b) (h b (by simp))
    have m := ih (fun c v => h c (List.mem_cons_of_mem _ v))
    simp only [total_cons,spill,mixed,f,g,Nat.zero_add]
    exact m

end Ternary.QuinceEven
