import Ternary.ReefCompactEliminate

/-! Sufficient separation of growth and cost for every prescribed rational power. -/
namespace Ternary.ReefProof
open Cycle Lift
set_option maxHeartbeats 9970000
set_option maxRecDepth 9976

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
open ReefCompact (Envelope)
def Rate (p q : Nat) :=
  ∃ C : Nat, 0<C ∧ Envelope p q C

theorem criterion (B : Portal k F A) (u : 2≤A) (v : k=2*A) (w : F≤k)
    (t : (base k F)^p≤A^q) : Rate p q := by
  have e : 0<base k F :=
    Nat.lt_of_lt_of_le (by decide) (ReefTest.size (by omega) (GroveBulk.positive B))
  refine ⟨_,?_,ReefCompact.envelope B u v w t⟩
  exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (ReefTest.positive B) e))
    (Nat.pow_pos (by decide))

theorem sufficient (D : ForkProof.Room k F) (u : 2≤A) (v : k=2*A) (w : F≤k)
    (t : (base k F)^p≤A^q) : Rate p q := by
  obtain ⟨B⟩ := GroveBulk.build D (by omega) v
  exact criterion B u v w t

end Ternary.ReefProof
