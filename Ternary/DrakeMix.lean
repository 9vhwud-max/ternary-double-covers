import Ternary.DrakeLedger
import Ternary.Layers

/-! Zeroth, first and second moments over weighted star layers. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
/-- A binomial sum, with a translating origin for induction. -/
def mix (P Q : Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, F, t => F t
  | n+1, F, t => P*mix P Q n F (t+1) + Q*mix P Q n F t

variable (P Q n : Nat)
theorem mix_add (F G : Nat → Nat) (t : Nat) :
    mix P Q n (fun s => F s + G s) t = mix P Q n F t + mix P Q n G t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind

theorem mix_mul (a : Nat) (F : Nat → Nat) (t : Nat) :
    mix P Q n (fun s => a*F s) t = a*mix P Q n F t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind

theorem mix_const (a t : Nat) :
    mix P Q n (fun _ => a) t = a*(P+Q)^n := by
  induction n generalizing t with
  | zero => simp [mix]
  | succ n ih => simp only [mix,ih,Nat.pow_succ]; grind

theorem mix_one (t : Nat) :
    (P+Q)*mix P Q n (fun s => s) t = (t*(P+Q)+n*P)*(P+Q)^n := by
  induction n generalizing t with
  | zero => simp only [mix,Nat.pow_zero]; grind
  | succ n ih =>
    have := ih (t+1)
    have := ih t
    simp only [mix,Nat.pow_succ]
    grind

theorem mix_two (t : Nat) :
    (P+Q)^2*mix P Q n (fun s => s^2) t =
      ((t*(P+Q)+n*P)^2+n*P*Q)*(P+Q)^n := by
  induction n generalizing t with
  | zero => simp only [mix,Nat.pow_zero]; grind
  | succ n ih =>
    have := ih (t+1)
    have := ih t
    rw [mix, Nat.pow_succ (P+Q) n]
    grind

end Ternary.Drake
