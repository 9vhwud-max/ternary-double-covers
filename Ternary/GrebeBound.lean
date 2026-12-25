import Ternary.GrebeEnvelope

/-! The leading constant 39/2 and an improved finite correction. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
open Drake (mix mix_add mix_const mix_mul mix_one mix_two mixLayer_total mixLayer_units)
theorem envelope_scaled {d k P Q : Nat} (hd : 410≤d) (hk : k≤d)
    (p : P=d+19) (q : Q=d+11) :
    P*(d+13)*((2*Q)^k*(G d k*(P+Q)^(d-k))) ≤ cap d*(2*(d+13))^d := by
  have := Nat.mul_le_mul_left (2^d) (envelope d k hd hk)
  unfold Z at this
  rw [show P+Q=2*(d+15) by omega,Nat.mul_pow,Nat.mul_pow 2 (d+15),Nat.mul_pow 2 (d+13)]
  have hp : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add,Nat.add_sub_of_le hk]
  subst P Q
  rw [← hp] at this ⊢
  grind

theorem unit_bound {P Q : Nat} (hd : 410≤d) (p : P=d+19) (q : Q=d+11) (b : Box d) :
    P*(d+13)*(d+15)*((2*Q)^pairs b*mix P Q (d-pairs b) (major d (pairs b)) 0) ≤
      cap d*(2*(d+13))^d +
        P*(d+13)*(d+15)*((2*Q)^pairs b*mix P Q (d-pairs b) (minor d (pairs b)) 0) := by
  have hk := pairs_le b
  have := Nat.mul_le_mul_left (P*(d+13)*(2*Q)^pairs b)
    (expectation (pairs b) (d-pairs b) d P Q (by omega) p q)
  have := envelope_scaled hd hk p q
  grind

theorem gross {P Q : Nat} (hd : 410≤d) (p : P=d+19) (q : Q=d+11) (h : Double L) :
    702*Q*(d*(d+13)+78)*(d+15)*(P+3*Q)^d ≤ cap d*(2*(d+13))^d*L.length := by
  have hb := accounts P Q h (by omega)
  unfold bank at hb
  rw [mixLayer_units P Q L (minor d),mixLayer_units P Q L (major d)] at hb
  have hc := total_le L _ _ (fun b _ => unit_bound hd p q b)
  rw [total_scale,total_plus,total_const,total_scale] at hc
  have ht := Nat.mul_le_mul_left (702*Q*(d+15)) (tilt_total P Q p q)
  have := Nat.mul_le_mul_left ((d+13)*(d+15)) hb
  grind

/-- No structural hypothesis on the cover, and no restriction on multiplicities
in its list of occurrences beyond the definition of an exact double cover. -/
theorem main_bound (h : Double L) : 39*2^d ≤ 2*(d+26)*L.length := by
  by_cases hd : 410≤d
  · have hu := gross hd rfl rfl h
    unfold cap at hu
    rw [show d+19+3*(d+11)=2*(2*(d+13)) by omega, Nat.mul_pow 2 (2*(d+13))] at hu
    have hp : 0<18*(d+11)*(d*(d+13)+78)*(d+15)*(2*(d+13))^d :=
      Nat.mul_pos (by grind) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hp
    grind
  · have := pine_bound h
    have := Nat.mul_le_mul_right L.length
      (show 39*(3*d+44) ≤ 57*(2*(d+26)) by omega)
    grind

theorem crossover (d : Nat) (hd : 417 ≤ d) :
    57*(2*(d+26)) < 39*(3*d+44) ∧
    58*(2*(d+26)) < 39*(3*(d+40)) := by omega

end Ternary.Grebe
