import Ternary.JasmineDriftPotential

/-! The potential increment is exactly the weighted tail. -/
namespace Ternary.JasmineDrift
open Cycle Lift
set_option maxHeartbeats 19030000
set_option maxRecDepth 19036

variable {Y S K P q h H X a b : Nat}
theorem step (q Y S h K P : Nat) :
    fund q Y S (h+1) (K+P)=fund q Y S h K+yieldAt q Y S P := by
  unfold fund yieldAt; grind

end Ternary.JasmineDrift
