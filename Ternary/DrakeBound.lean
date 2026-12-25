import Ternary.DrakeRoof

/-! A leading constant of 58/3 without restrictions on the cover. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem unit_bound {P Q : Nat} (hd : 1000≤d) (p : P=d+37) (q : Q=d+29) (b : Box d) :
    P*((2*Q)^pairs b*mix P Q (d-pairs b) (plus d (pairs b)) 0) ≤
      36*Q*d*(d+40)*(2*(d+31))^d +
        P*((2*Q)^pairs b*mix P Q (d-pairs b) (minor d (pairs b)) 0) := by
  have hk := pairs_le b
  have := Nat.mul_le_mul_left (P*(2*Q)^pairs b)
    (expectation (pairs b) (d-pairs b) d P Q (by omega) p q)
  have := envelope_scaled hd hk p q
  grind

theorem gross {P Q : Nat} (hd : 1000≤d) (p : P=d+37) (q : Q=d+29) (h : Double L) :
    696*d*Q*(P+3*Q)^d ≤ 36*Q*d*(d+40)*(2*(d+31))^d*L.length := by
  have hb := receipts P Q p q h
  rw [mixLayer_units P Q L (minor d),mixLayer_units P Q L (plus d)] at hb
  have hc := total_le L _ _ (fun b _ => unit_bound hd p q b)
  rw [total_scale,total_plus,total_const,total_scale] at hc
  omega

theorem main_bound (h : Double L) : 58*2^d ≤ 3*(d+40)*L.length := by
  by_cases hd : 1000≤d
  · have hu := gross hd rfl rfl h
    rw [show d+37+3*(d+29)=2*(2*(d+31)) by omega, Nat.mul_pow 2 (2*(d+31))] at hu
    have hp : 0<12*d*(d+29)*(2*(d+31))^d :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hp
    grind
  · have := pine_bound h
    have := Nat.mul_le_mul_right L.length
      (show 58*(3*d+44) ≤ 57*(3*(d+40)) by omega)
    grind

theorem crossover (d : Nat) (hd : 1430 ≤ d) :
    57*(3*(d+40)) < 58*(3*d+44) := by omega

end Ternary.Drake
