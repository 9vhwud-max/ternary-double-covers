import Ternary.OrangebreastNeeded

/-! Scaling the depth and column estimates. -/
namespace Ternary.Siberianjay
open Lower Chart
set_option maxHeartbeats 5970000
set_option maxRecDepth 5976

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer
open Goosefinch
open Lightwing
open Cloudfinch
open Orangebreast
variable {Q M H : Nat}

theorem headroom (p : 10 ≤ Q) : 7*Q+(36*Q^3+2) ≤ 37*Q^3 := by
  have h := Nat.mul_le_mul_right Q (Nat.pow_le_pow_left p 2)
  grind

theorem cleared (p : 10 ≤ Q) {D : Nat}
    (t : 7*Q*D ≤ 13*(7*Q)*d^4*M + 256*(36*Q^3+2)*d^5*H) :
    D ≤ 13*d^4*M + 1354*Q^2*d^5*H := by
  have b : 36*Q^3+2 ≤ 37*Q^3 := Nat.le_trans (Nat.le_add_left ..) (headroom p)
  have u := Nat.mul_le_mul_right (256*d^5*H) b
  have v := Nat.zero_le (Q^3*d^5*H)
  apply Nat.le_of_mul_le_mul_left _ (show 0<7*Q by omega)
  grind

theorem line_cube (p : 10 ≤ Q) : (36*Q^3+2)^3 ≤ 47000*Q^9 := by
  have b := Nat.pow_le_pow_left p 3
  have u : 20*(36*Q^3+2) ≤ 721*Q^3 := by omega
  have t := Nat.pow_le_pow_left u 3
  rw [Nat.mul_pow 20] at t
  have v := Nat.zero_le (Q^9)
  clear p b u
  grind

theorem reduced (M H : Nat) (g : 100*d ≤ 103*Q^4) :
    3*(108*d*(90*Q^2*d)^3+96*(7*Q)*(47000*Q^9*d^3))*M +
      486*(90*Q^2*d)*(13*d^4*M + 1354*Q^2*d^5*H)
    ≤ 216*(90*Q^2*d)^2*(194*Q^6*d*M + 34*d^4*H) := by
  have l : 3*(108*d*(90*Q^2*d)^3+96*(7*Q)*(47000*Q^9*d^3))*M +
      486*(90*Q^2*d)*(13*d^4*M + 1354*Q^2*d^5*H) =
      236196000*(Q^6*d^4*M)+94752000*(Q^10*d^3*M)+568620*(Q^2*d^5*M)+59223960*(Q^4*d^6*H) := by
    clear g
    grind
  have r : 216*(90*Q^2*d)^2*(194*Q^6*d*M + 34*d^4*H) =
      339422400*(Q^10*d^3*M)+59486400*(Q^4*d^6*H) := by
    clear g l
    grind
  have q : 3*d^2 ≤ 4*Q^8 := by
    have := Nat.pow_le_pow_left g 2
    have := Nat.zero_le (Q^8)
    grind
  have b : 3*(Q^2*d^5*M) ≤ 4*(Q^10*d^3*M) := by
    have := Nat.mul_le_mul_left (Q^2*d^3*M) q
    grind
  have a : 100*(Q^6*d^4*M) ≤ 103*(Q^10*d^3*M) := by
    have := Nat.mul_le_mul_left (Q^6*d^3*M) g
    grind
  rw [l,r]
  clear g q l r
  omega

theorem scale_arrivals (hd : 1 ≤ d) (p : 10 ≤ Q) (g : 100*d ≤ 103*Q^4) {E D : Nat}
    (t : 216*(90*Q^2*d)^2*E ≤
      3*(108*d*(90*Q^2*d)^3+96*(7*Q)*((36*Q^3+2)*d)^3)*M + 486*(90*Q^2*d)*D)
    (u : D ≤ 13*d^4*M + 1354*Q^2*d^5*H) :
    E ≤ 194*Q^6*d*M + 34*d^4*H := by
  have bc : ((36*Q^3+2)*d)^3 ≤ 47000*Q^9*d^3 := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (line_cube p)
  apply Nat.le_of_mul_le_mul_left _ (show 0<216*(90*Q^2*d)^2 from
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) hd)))
  apply Nat.le_trans t
  apply Nat.le_trans _ (reduced M H g)
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ u)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ bc)

end Ternary.Siberianjay
