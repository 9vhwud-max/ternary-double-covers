import Ternary.JasmineDensityLight

/-! Integral upper steps for both auxiliary parameters. -/
namespace Ternary.JasmineRounding
open Cycle Lift
set_option maxHeartbeats 19250000
set_option maxRecDepth 19256

variable {q n j c r D : Nat}
def high (a b : Nat) := a/b+1

theorem bounds {u : Nat} (p : 0<u) (a : Nat) :
    0<high a u ∧ a≤u*high a u ∧ u*high a u≤a+u := by
  have f := Nat.mod_add_div a u
  have b := Nat.mod_lt a p
  unfold high
  rw [Nat.mul_succ]
  exact ⟨Nat.succ_pos _, by omega, by omega⟩

end Ternary.JasmineRounding
