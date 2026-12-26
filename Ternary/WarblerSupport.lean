import Ternary.WarblerLine

/-! The tilted bound after removing exactly one ordinary box. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem tangent_total {q m W Y P F M l : Nat} (p : 0 < q)
    (e : Y+P = W*m) (z : F ≤ 2*M) (x : m*l+2*P ≤ m*W)
    (h : let n := W+l
         let U := (q+1)^n * q^(2*W)
         ((q+1)*U)*m + U*(2*Y) ≤ ((q+1)*q^n)*F + n*U*m) :
    m * middle q^W * (q+1)^l ≤ 2*M*q^l := by
  let U := (q+1)^(W+l) * q^(2*W)
  have t : (W+l)*m ≤ 2*Y := by grind
  have v : U*((W+l)*m) ≤ U*(2*Y) := Nat.mul_le_mul_left _ t
  have z' := Nat.mul_le_mul_left ((q+1)*q^(W+l)) z
  have a : U*m ≤ q^(W+l) * (2*M) := by
    dsimp only at h
    change ((q+1)*U)*m + U*(2*Y) ≤ ((q+1)*q^(W+l))*F + (W+l)*U*m at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
    grind
  unfold U at a
  rw [Nat.pow_add (q+1),Nat.pow_add q, Nat.two_mul,Nat.pow_add q] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p : 0 < q^W)
  rw [middle,Nat.mul_pow]
  grind

theorem support (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (u : units a = 1) (w : Nat → Nat) {q l : Nat} (p : 0 < q)
    (x : 2^(bridges r a.1) * l + 2*payout L r a.1 w ≤
         2^(bridges r a.1) * total (axes r a.1) w) :
    2^(bridges r a.1) * middle q ^ total (axes r a.1) w * (q+1)^l ≤
        2*norm q w r a.1*q^l := by
  obtain ⟨R,hr⟩ := deduct ha u
  obtain ⟨v,e,z⟩ := remaining (a:=a) t h hr w q
  have y := score_support p R w r a.1 (total (axes r a.1) w+l)
  dsimp only at y
  rw [v] at y
  exact tangent_total p e z x y

theorem cancel_norm {q l W Q M m : Nat} (p : 0 < q) (pm : 0 < m)
    (e : m * middle q^W * (q+1)^l ≤ 2*M*q^l)
    (v : M*denom q^Q ≤ m * middle q^W * top q^Q) :
    denom q^Q * (q+1)^l ≤ 2 * top q^Q * q^l := by
  have a := Nat.mul_le_mul_right (denom q^Q) e
  have b := Nat.mul_le_mul_right (2*q^l) v
  have w : 0 < middle q := Nat.mul_pos p (Nat.succ_pos _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pm (Nat.pow_pos w : 0 < middle q^W))
  grind

end Ternary.Warbler
