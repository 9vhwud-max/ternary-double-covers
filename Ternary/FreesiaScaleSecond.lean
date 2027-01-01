import Ternary.FreesiaScaleFirst

/-! The exact cost for two marked positions. -/
namespace Ternary.FreesiaScale
open Cycle Lift
set_option maxHeartbeats 17160000
set_option maxRecDepth 17166

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
theorem two_draws (X : List α) (n : Nat) (g : α → α → Nat) :
    X.length^2*total (sample n X) (forward g) =
      cost n*X.length^n*total X (fun a => total X (g a)) := by
  induction n with
  | zero => simp [sample_empty,forward,cost]
  | succ n ih =>
    have u (a : α) := one_draw X n (g a)
    have v := congrArg (total X) (funext u)
    rw [total_scale,total_scale] at v
    rw [sample_sum,cost,Nat.pow_succ X.length n]
    simp only [forward,total_plus,total_const]
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
    congr 1
    · rw [Nat.pow_two, Nat.mul_assoc, v]
      ac_rfl
    · rw [←Nat.mul_assoc, ih]
      ac_rfl

end Ternary.FreesiaScale
