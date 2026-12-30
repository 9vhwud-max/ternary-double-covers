import Ternary.LackeyAbsorb

/-! Cancellation in the two mass ranges. -/
namespace Ternary.Lackey
open Lower Chart
set_option maxHeartbeats 5850000
set_option maxRecDepth 5856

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
open Bluecap
open Tigerfinch
open Grayhood
open Tangara
open Topknot
open Yellowwing

theorem easy_range {d W M H : Nat} (hd : 1≤d) (hw : W ≤ 128*M)
    (hk : 6*W ≤ (d+3)*M) : W^5 ≤ 2*d^4*M^5+16*d^5*M^4*H := by
  apply Nat.le_trans _ (Nat.le_add_right ..)
  by_cases e : d≤2
  · have := Nat.mul_le_mul_right M e
    have g : W≤M := by grind
    have := Nat.pow_le_pow_left g 5
    have := Nat.mul_le_mul_right (M^5) (Nat.pow_le_pow_left hd 4)
    grind
  have := Nat.mul_le_mul_right M (show 3≤d by omega)
  have f : 3*W≤d*M := by grind
  have := Nat.mul_le_mul (Nat.pow_le_pow_left f 4) hw
  have u : 0 ≤ d^4*M^5 := Nat.zero_le _
  grind

theorem large_range {d W M H G S T : Nat} (hd : 2400≤d) (hw : 0<W) (hg : 2*G≤d)
    (hh : 4*H≤M) (hs : 128*M≤W) (gu : 128*(G*M) ≤ 1193*W)
    (base : 106*d*W^3 ≤ M^2*S)
    (ft : S ≤ 42*d^3*M+128*G*d^3*H+8*T)
    (st : 2*T^2 ≤ d^2*M*(50*G*d^4*M+256*G*d^5*H)) :
    W^5 ≤ 2*d^4*M^5+16*d^5*M^4*H := by
  have a := Nat.pow_le_pow_left base 2
  have b := Nat.mul_le_mul_left ((M^2)^2) (collapse hd hg hh hs gu ft st)
  rw [Nat.mul_pow (M^2)] at a
  have := Nat.le_trans a b
  apply Nat.le_of_mul_le_mul_left _ (show 0<106^2*d^2*W from Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) hw)
  grind

end Ternary.Lackey
