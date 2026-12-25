import Ternary.ShrikeSum
import Ternary.DrakeVariance

/-! Two signed moments give a quadratic in the rank with a negative linear term. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt collect spend factor)
open Drake (mix mix_add mix_const mix_mul mix_one mix_two mixLayer_total mixLayer_units)
theorem tilt_total (P Q : Nat) (p : P=d+81) (q : Q=d+73) :
    (d*(d+75)+450)*(P+3*Q)^d ≤ (d+75)*census (d:=d) P Q tilt := by
  have ht := census_mono P Q (fun c : Window d =>
    show 2*d+6 ≤ tilt c + 4*stars c by unfold tilt; omega)
  rw [census_const,census_add,census_mul] at ht
  have he := mixLayer_total P Q (fun s => s) d
  change census P Q (d:=d) stars = _ at he
  rw [he] at ht
  have h1 := mix_one P (3*Q) d 0
  have := Nat.mul_le_mul_left (d+75) ht
  subst P Q
  grind

private theorem bias (k n P Q : Nat) (p : P=k+n+81) (q : Q=k+n+73) :
    2*n*(P+Q) ≤ 4*n*P ∧
    (2*n+6)^2*(P+Q)^2 + 16*((n*P)^2+n*P*Q) ≤
      8*(2*n+6)*(P+Q)*n*P+(4*n+36)*(P+Q)^2 := by
  subst P Q
  constructor <;> grind

theorem central (k n P Q : Nat) (p : P=k+n+81) (q : Q=k+n+73) :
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

def G (d k : Nat) := 18*k^2 + 289*d + 63*(d-k) + 2430

theorem expectation (k n d P Q : Nat) (hk : d=k+n) (p : P=d+81) (q : Q=d+73) :
    mix P Q n (major d k) 0 ≤
      G d k*(P+Q)^n + mix P Q n (minor d k) 0 := by
  obtain ⟨h₁,h₂⟩ := central k n P Q (by omega) (by omega)
  have hm := Nat.mul_le_mul_left (9*k+45) h₁
  unfold major minor G
  simp only [mix_add,mix_const,mix_mul]
  rw [mix_mul P Q n (924*k) (fun s => s),mix_mul P Q n (480*(2*d+6)) (fun s => s),
    mix_mul P Q n 180 (fun s => s),show d-k=n by omega]
  subst d
  grind

end Ternary.Shrike
