import Ternary.QuinceOrdinaryUnion

/-! Size of a low trace from its sides. -/
namespace Ternary.QuinceCount
open Cycle Lift
set_option maxHeartbeats 24260000
set_option maxRecDepth 24266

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
def ordinary : {d : Nat} → Colors d → Box d → Nat
  | 0,_,_ => 1
  | _+1,e,b => ways (e 0) b.1*ordinary (cut e) b.2

theorem product (e : Colors d) (b : Box d) : area (face e b)=ordinary e b := by
  induction d with
  | zero => rfl
  | succ d ih => rw [union,ordinary,ih]

end Ternary.QuinceCount
