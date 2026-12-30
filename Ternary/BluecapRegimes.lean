import Ternary.BluecapSquare

/-! Clearing both sides of the cutoff. -/
namespace Ternary.Bluecap
open Lower Chart
set_option maxHeartbeats 5790000
set_option maxRecDepth 5796

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza
open Cloudfinch

theorem low_ratio {d W M : Nat} (hd : 1≤d) (hw : W≤64*M)
    (he : 6*W≤(d+3)*M) : W^5≤2*d^4*M^5 := by
  by_cases e : d=1
  · subst d
    have := Nat.pow_le_pow_left (show W≤M by omega) 5
    grind
  have t := Nat.mul_le_mul_right M (show 2≤d by omega)
  have f : 12*W≤5*d*M := by grind
  have g := Nat.mul_le_mul (Nat.pow_le_pow_left f 4) hw
  have : 0 ≤ d^4*M^5 := Nat.zero_le _
  grind

theorem high_ratio {d W M H K S T r : Nat} (hd : 1≤d)
    (hs : 64*M ≤ W) (hu : r*M ≤ 5*W) (hl : 5*W ≤ (r+1)*M)
    (hk : 6*W ≤ 3*M+2*K) (hh : 4*H ≤ M)
    (hc : 24*d*r^2*K ≤ 8*S+9*d*r^3*M)
    (sm : S ≤ 42*d^3*M+128*d^4*H+8*T)
    (tm : 2*T^2 ≤ d^2*M*(50*(r+1)*d^4*M+256*d^6*H)) :
    W^6 ≤ 2*d^4*W*M^5+6*d^6*M^5*H := by
  have a := Nat.pow_le_pow_left (threshold hs hu hl hk hc) 2
  have q : 64*((r+1)*M) ≤ 321*W := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have b := Nat.mul_le_mul_left ((M^2)^2) (square_cap hs hh q tm sm)
  rw [Nat.mul_pow (M^2)] at a
  have f := Nat.le_trans a b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6400*d^2 from
    Nat.mul_pos (by decide) (Nat.pow_pos hd))
  grind

end Ternary.Bluecap
