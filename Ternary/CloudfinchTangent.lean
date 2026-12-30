import Ternary.TopazaFlux

/-! A two-piece tangent to an integer-weighted cubic. -/
namespace Ternary.Cloudfinch
open Lower Chart
set_option maxHeartbeats 5780000
set_option maxRecDepth 5786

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

/-- The extra unit compensates for rounding down at high degrees. -/
def quoteAt (d r A : Nat) := if A ≤ r then d else d*r/A + 1

theorem quote_cap {d : Nat} (hd : 1≤d) (r A : Nat) : quoteAt d r A ≤ d := by
  unfold quoteAt
  split
  · exact Nat.le_refl _
  next h =>
    have p : r < A := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<A)).mpr
      (Nat.mul_lt_mul_of_pos_left p hd)

theorem quote_bill {d A : Nat} (ha : A ≤ d) (r : Nat) :
    quoteAt d r A * A ≤ (r+1)*d := by
  unfold quoteAt
  split
  · next h => have := Nat.mul_le_mul_left d h; grind
  have := Nat.div_mul_le_self (d*r) A
  grind

theorem quote_full {d r A : Nat} (ha : r<A) : d*r ≤ quoteAt d r A * A := by
  rw [quoteAt,ite_eq_right (by omega),Nat.add_mul,Nat.one_mul,Nat.mul_comm (d*r/A)]
  have := Nat.div_add_mod (d*r) A
  have := Nat.mod_lt (d*r) (by omega : 0<A)
  omega

theorem tangent (d r A : Nat) :
    12*d*r^2*A ≤ 4*(quoteAt d r A * A^3) + 9*d*r^3 := by
  by_cases h : A≤r
  · rw [quoteAt,ite_eq_left h]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 0 ≤ d*A^3 := Nat.zero_le _
    have b : 0 ≤ d*A^2*s := Nat.zero_le _
    have c : 0 ≤ d*A*s^2 := Nat.zero_le _
    have g : 0 ≤ d*s^3 := Nat.zero_le _
    grind
  have lo := Nat.mul_le_mul_right (4*A^2) (quote_full (d:=d) (by omega : r<A))
  have hi := Nat.mul_le_mul_left (d*r) (sq_amgm (2*A) (3*r))
  grind

end Ternary.Cloudfinch
