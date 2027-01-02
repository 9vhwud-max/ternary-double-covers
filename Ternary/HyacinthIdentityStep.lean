import Ternary.HyacinthIdentityBound

/-! The potential increases by exactly two copies of the preceding estimate. -/
namespace Ternary.HyacinthIdentity
open Cycle Lift
set_option maxHeartbeats 18300000
set_option maxRecDepth 18306

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
theorem advance {D S D' S' : Nat} (p : Potential q Y Z H D S)
    (b : Y*(H+1)*S≤H*q*Z)
    (e : (H+1)*(H+2)*S' + q*D = (H+1)*(H+2)*S + q*D') :
    Potential q Y Z (H+1) D' S' := by
  unfold Potential at *
  have k := congrArg (Y*·) e
  grind

end Ternary.HyacinthIdentity
