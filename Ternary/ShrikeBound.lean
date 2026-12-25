import Ternary.ShrikeEnvelope
import Ternary.GrebeBound

/-! A leading constant of twenty from exposed corners, with explicit finite correction. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt collect spend factor)
open Drake (mix mix_add mix_const mix_mul mix_one mix_two mixLayer_total mixLayer_units)
theorem envelope_scaled {d k P Q : Nat} (hd : 2000≤d) (hk : k≤d)
    (p : P=d+81) (q : Q=d+73) :
    2*P*(d+75)*((2*Q)^k*(G d k*(P+Q)^(d-k))) ≤ ceiling d*(2*(d+75))^d := by
  have := Nat.mul_le_mul_left (2^d) (envelope d k hd hk)
  unfold Z at this
  rw [show P+Q=2*(d+77) by omega,Nat.mul_pow,Nat.mul_pow 2 (d+77),Nat.mul_pow 2 (d+75)]
  have hp : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add,Nat.add_sub_of_le hk]
  subst P Q
  rw [← hp] at this ⊢
  grind

theorem unit_bound {P Q : Nat} (hd : 2000≤d) (p : P=d+81) (q : Q=d+73) (b : Box d) :
    2*P*(d+75)*((2*Q)^pairs b*mix P Q (d-pairs b) (major d (pairs b)) 0) ≤
      ceiling d*(2*(d+75))^d +
        2*P*(d+75)*((2*Q)^pairs b*mix P Q (d-pairs b) (minor d (pairs b)) 0) := by
  have hk := pairs_le b
  have := Nat.mul_le_mul_left (2*P*(d+75)*(2*Q)^pairs b)
    (expectation (pairs b) (d-pairs b) d P Q (by omega) p q)
  have := envelope_scaled hd hk p q
  grind

theorem gross {P Q : Nat} (hd : 2000≤d) (p : P=d+81) (q : Q=d+73) (h : Double L) :
    180*Q*(d*(d+75)+450)*(P+3*Q)^d ≤ ceiling d*(2*(d+75))^d*L.length := by
  have hb := accounts P Q h (by omega)
  unfold bank at hb
  rw [mixLayer_units P Q L (minor d),mixLayer_units P Q L (major d)] at hb
  have hc := total_le L _ _ (fun b _ => unit_bound hd p q b)
  rw [total_scale,total_plus,total_const,total_scale] at hc
  have ht := Nat.mul_le_mul_left (180*Q) (tilt_total P Q p q)
  have := Nat.mul_le_mul_left (2*(d+75)) hb
  grind

/-- No restriction on support, overlap classes, or the number of axes. -/
theorem main_bound (h : Double L) : 20*2^d ≤ (d+80)*L.length := by
  by_cases hd : 2000≤d
  · have hu := gross hd rfl rfl h
    unfold ceiling at hu
    rw [show d+81+3*(d+73)=2*(2*(d+75)) by omega, Nat.mul_pow 2 (2*(d+75))] at hu
    have hp : 0<9*(d+73)*(d*(d+75)+450)*(2*(d+75))^d :=
      Nat.mul_pos (by grind) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hp
    grind
  · have := Grebe.main_bound h
    have := Nat.mul_le_mul_right L.length
      (show 40*(d+26) ≤ 39*(d+80) by omega)
    grind

theorem crossover (d : Nat) (hd : 2081 ≤ d) :
    39*(d+80) < 40*(d+26) ∧ 57*(d+80) < 20*(3*d+44) := by omega

end Ternary.Shrike
