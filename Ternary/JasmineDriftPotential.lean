import Ternary.JasmineCutRatio

/-! Pay an additive error with a linear reserve. -/
namespace Ternary.JasmineDrift
open Cycle Lift
set_option maxHeartbeats 19030000
set_option maxRecDepth 19036

variable {Y S K P q h H X a b : Nat}
def fund (q Y S h K : Nat) := (q-1)*Y*K+h*S

def yieldAt (q Y S P : Nat) := (q-1)*Y*P+S

theorem paid (w : 1≤q) (e : Y*K≤q*Y*h*P+h*S) :
    fund q Y S h K≤q*h*yieldAt q Y S P := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le w
  have t := Nat.mul_le_mul_left b e
  unfold fund yieldAt
  rw [Nat.add_sub_cancel_left]
  grind

end Ternary.JasmineDrift
