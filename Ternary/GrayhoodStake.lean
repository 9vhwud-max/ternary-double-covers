import Ternary.TigerfinchPanel

/-! Three unequal sibling degrees retain at least eight elevenths of a truncated moment. -/
namespace Ternary.Grayhood
open Lower Chart
set_option maxHeartbeats 5810000
set_option maxRecDepth 5816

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

/-- Receipt potential, quadratic below the threshold and linear above. -/
def stake (d r a : Nat) := d*min r a*a

theorem three_max (a b c : Nat) :
    8 * max a (max b c) * (a+b+c) ≤ 11 * (a^2+b^2+c^2) := by
  have aux (x y z : Nat) : 8*x*(x+y+z) ≤ 11*(x^2+y^2+z^2) := by
    have := sq_amgm (4*x) (11*y)
    have := sq_amgm (4*x) (11*z)
    have q : 0 ≤ x^2 := Nat.zero_le _
    grind
  have a1 := aux a b c
  have b1 := aux b a c
  have c1 := aux c a b
  have e : max a (max b c)=a ∨ max a (max b c)=b ∨ max a (max b c)=c := by omega
  rcases e with e|e|e <;> rw [e] <;> grind

theorem stake_small (d r a : Nat) : stake d r a ≤ d*a^2 := by
  have := Nat.mul_le_mul_left (d*a) (Nat.min_le_right r a)
  unfold stake; grind

theorem stake_large (d r a : Nat) : stake d r a ≤ d*r*a := by
  have := Nat.mul_le_mul_left (d*a) (Nat.min_le_left r a)
  unfold stake; grind

theorem three_prices (d r a b c : Nat) :
    8*(stake d r a + stake d r b + stake d r c) ≤
      11 * quoteAt d r (max a (max b c)) * (a^2+b^2+c^2) := by
  by_cases e : max a (max b c) ≤ r
  · rw [quoteAt,ite_eq_left e]
    have := stake_small d r a
    have := stake_small d r b
    have := stake_small d r c
    grind
  have q := quote_full (d:=d) (Nat.lt_of_not_ge e)
  have := Nat.mul_le_mul_right (8*(a+b+c)) q
  have := Nat.mul_le_mul_left (quoteAt d r (max a (max b c))) (three_max a b c)
  have := stake_large d r a
  have := stake_large d r b
  have := stake_large d r c
  grind

end Ternary.Grayhood
