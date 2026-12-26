import Ternary.WarblerNorm

/-! A supporting line for each contributing occurrence. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Multiply a local geometric tangent by the whole zeroth coefficient. -/
theorem support_line {q x n V f W : Nat} (p : 0 < q)
    (e : V * q^(2*W) * (q+1)^x ≤ f*q^x) :
    let U := (q+1)^n * q^(2*W)
    ((q+1)*U)*V + U*(x*V) ≤ ((q+1)*q^n)*f + n*U*V := by
  have h := Nat.mul_le_mul_right (V*q^(2*W)) (tangent q x n)
  have z := Nat.mul_le_mul_left ((q+1)*q^n) e
  dsimp only
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p : 0 < q^x)
  grind

theorem score_support {q : Nat} (p : 0 < q) (R : List (Item d)) (w : Nat → Nat)
    (r : Point d) (b : Box d) (n : Nat) :
    let U := (q+1)^n * q^(2*total (axes r b) w)
    let V := Tropicbird.weighted R fun c => layer r b c 0
    let Y := Tropicbird.weighted R fun c => score w r b c * layer r b c 0
    ((q+1)*U)*V + U*(2*Y) ≤ ((q+1)*q^n)*Tropicbird.weighted R (value q w r b) + n*U*V := by
  have h := wle (fun c => support_line (n:=n) p (lower_hit q w r b c)) R
  simp only [Nat.mul_assoc 2 (score _ _ _ _),wplus,wscale] at h
  exact h

theorem remaining (t : Twice L) (h : matchesAt r a.1 = 0)
    {R : List (Item d)} (hr : ∀ f, Tropicbird.weighted L f =
      f a.1 + Tropicbird.weighted R f) (w : Nat → Nat) (q : Nat) :
    Tropicbird.weighted R (fun c => layer r a.1 c 0) = 2^(bridges r a.1) ∧
    Tropicbird.weighted R (fun c => score w r a.1 c * layer r a.1 c 0) +
      payout L r a.1 w = total (axes r a.1) w * 2^(bridges r a.1) ∧
    Tropicbird.weighted R (value q w r a.1) ≤ 2*norm q w r a.1 := by
  have e := (ledger t h).1
  have v := joint t h w
  have z := total_value t q w r a.1
  dsimp only at e
  rw [hr,mass_self h] at e
  rw [hr,self_score,Nat.zero_mul,Nat.zero_add] at v
  rw [hr] at z
  exact ⟨by omega,v,by omega⟩

end Ternary.Warbler
