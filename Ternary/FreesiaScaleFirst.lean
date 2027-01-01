import Ternary.FreesiaPairsPigeonhole

/-! A sampled word with one marked position. -/
namespace Ternary.FreesiaScale
open Cycle Lift
set_option maxHeartbeats 17160000
set_option maxRecDepth 17166

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
/-- Count pairs of positions, not pairs of values. -/
def cost : Nat → Nat
  | 0 => 0
  | n+1 => n + cost n

theorem cost_eq (n : Nat) : 2 * cost n + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cost]; grind

theorem one_draw (X : List α) (n : Nat) (f : α → Nat) :
    X.length*total (sample n X) (fun x => total x f) =
      n*X.length^n*total X f := by
  cases n with
  | zero => simp [sample_empty]
  | succ n =>
    rw [symmetric_sum X n (fun _ => f) (fun _ _ _ _ => rfl)]
    rw [total_const,sample_card,Nat.pow_succ]
    ac_rfl

end Ternary.FreesiaScale
