import Ternary.JasmineBlockSerial

/-! The accumulated normalizing constant. -/
namespace Ternary.JasminePower
open Cycle Lift
set_option maxHeartbeats 18900000
set_option maxRecDepth 18906

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
open JasmineBlock
theorem raising (cc : s≤l*r^2) : expense r^s ≤ 2^l*credit r^s := by
  rw [(budget r).1]
  exact serial _ _ _ _ (budget r).2 cc

end Ternary.JasminePower
