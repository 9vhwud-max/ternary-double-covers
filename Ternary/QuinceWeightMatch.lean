import Ternary.QuinceTraceExact

/-! Number of pairs missing the reference. -/
namespace Ternary.QuinceWeight
open Cycle Lift
set_option maxHeartbeats 24280000
set_option maxRecDepth 24286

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
def skips (v : Fin 3) : Side → Nat
  | .one _ => 0
  | .omitOne a => if a=v then 1 else 0

def misses : {d : Nat} → Colors d → Box d → Nat
  | 0,_,_ => 0
  | _+1,e,b => skips (e 0) b.1+misses (cut e) b.2

theorem match_le (e : Colors d) (b : Box d) : misses e b≤pairs b := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have z := ih (cut e) b.2
    rw [misses,pairs]
    cases b.1 <;> simp only [skips] <;> first | omega | split <;> omega

end Ternary.QuinceWeight
