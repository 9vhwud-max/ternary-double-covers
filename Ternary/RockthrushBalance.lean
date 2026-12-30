import Ternary.RockthrushStrip

/-! Signed mass of a physical strip. -/
namespace Ternary.Rockthrush
open Lower Chart
set_option maxHeartbeats 5280000
set_option maxRecDepth 5286

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}

/-- Restricting a coordinate to a constant pair still gives signed mass two. -/
theorem balance (e : Sheet d) :
    2^singles e * scan e false (fun _ => 1) =
    2^d + 2^singles e * scan e true (fun _ => 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih e.2
    rw [scan_split,scan_split,singles,Nat.pow_succ]
    cases a : e.1 with
    | none => simp only [port,Nat.add_zero,Nat.one_mul,Nat.mul_add,Bool.not_true,
        Bool.not_false];omega
    | some s =>
      cases s <;> rename_i v <;>
        rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;>
        simp [port,Side.hit,zed,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,
          Nat.mul_left_comm (2^singles e.2) 2] <;> omega

end Ternary.Rockthrush
