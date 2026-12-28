import Ternary.WaxwingLink

/-! Triangle inequality in multiplicative form for aligned boxes. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

theorem metric (h : Same a b) (t : Same a c) :
    link a b*link a c≤2^d*link b c := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have q := ih (a:=a.2) (b:=b.2) (c:=c.2) (fun i => h i.succ) (fun i => t i.succ)
    have u := Nat.mul_le_mul (scaled a.1 b.1 c.1 (h 0) (t 0)) q
    rw [step,step,step,Nat.pow_succ]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))

theorem near (h : Same a b) (t : Same a c) (e : 2^d≤2*link a b) :
    link a c≤2*link b c := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  have u := Nat.mul_le_mul_right (link a c) e
  rw [Nat.mul_assoc] at u
  rw [Nat.mul_left_comm (2^d) 2]
  exact Nat.le_trans u (Nat.mul_le_mul_left 2 (metric h t))

theorem aligned (h : Panel A) (m : a∈A) (n : b∈A) : Same a b :=
  panel_align h m (fun _ => rfl) b n

end Ternary.Waxwing
