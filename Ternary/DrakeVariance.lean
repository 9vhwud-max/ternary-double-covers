import Ternary.DrakeMean

/-! At a mark of rank k the untruncated tilt has small second moment about 2k. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
private theorem bias (k n P Q : Nat) (p : P=k+n+37) (q : Q=k+n+29) :
    2*n*(P+Q) ≤ 4*n*P ∧
    (2*n+6)^2*(P+Q)^2 + 16*((n*P)^2+n*P*Q) ≤
      8*(2*n+6)*(P+Q)*n*P+(4*n+36)*(P+Q)^2 := by
  subst P Q
  constructor <;> grind

theorem central (k n P Q : Nat) (p : P=k+n+37) (q : Q=k+n+29) :
    2*n*(P+Q)^n ≤ 4*mix P Q n (fun s => s) 0 ∧
    (2*n+6)^2*(P+Q)^n + 16*mix P Q n (fun s => s^2) 0 ≤
      8*(2*n+6)*mix P Q n (fun s => s) 0 + (4*n+36)*(P+Q)^n := by
  obtain ⟨h₁,h₂⟩ := bias k n P Q p q
  have h := mix_one P Q n 0
  have g := mix_two P Q n 0
  have hp : 0<P+Q := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    have := Nat.mul_le_mul_right ((P+Q)^n) h₁
    grind
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hp)
    have := Nat.mul_le_mul_right ((P+Q)^n) h₂
    have hm := congrArg (fun x => 8*(2*n+6)*(P+Q)*x) h
    grind

def G (d k : Nat) := 144*k^2 + 316*k + 1044*d + 5220

theorem expectation (k n d P Q : Nat) (hk : d=k+n) (p : P=d+37) (q : Q=d+29) :
    mix P Q n (plus d k) 0 ≤
      G d k*(P+Q)^n + mix P Q n (minor d k) 0 := by
  obtain ⟨h₁,h₂⟩ := central k n P Q (by omega) (by omega)
  have hm := Nat.mul_le_mul_left (72*k) h₁
  unfold plus major minor G
  simp only [mix_add,mix_const,mix_mul]
  rw [mix_mul P Q n (1104*k) (fun s => s),mix_mul P Q n (696*(2*d+6)) (fun s => s)]
  subst d
  grind

end Ternary.Drake
