import Ternary.GrebeLight

/-! Pay the bill using the available degree-square reserve. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
theorem middle (l k a n r : Nat) (ha : a≤k)
    (hr : 72*k*n + 8*(k-a)^3 ≤ 48*k*(k-a)^2 + 18*r) :
    k*(117*(3*l*(93*a) + 96*(8*n) +
      88*(4*(a*(k-a))+a)) + 384*(344*k*l)) ≤
    k*(384*main l k + 117*(88*(a*a))) + 117*192*r := by
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have := Nat.mul_le_mul_left (a+y)
    (Flag.square (128*208*l) (128*344*(a+y)+117*93*a))
  have := Nat.mul_le_mul_left y (Flag.square (16*a) (5*y))
  have := Nat.zero_le (a^3)
  have := Nat.zero_le (a^2*y)
  have := Nat.zero_le (a*y^2)
  have := Nat.zero_le (y^3)
  have := Nat.zero_le (a^2)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (y^2)
  unfold main
  grind

theorem large (l k a n r : Nat) (ha : a≤k)
    (hr : 72*k*n + 8*(k-a)^3 ≤ 48*k*(k-a)^2 + 18*r) :
    k*(117*(3*l*(64*a) + 96*(8*n) +
      88*(4*(a*(k-a)))) + 384*(344*k*l)) ≤
    k*(384*main l k) + 117*192*r := by
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have := Nat.mul_le_mul_left (a+y)
    (Flag.square (128*208*l) (128*344*(a+y)+117*64*a))
  have := Nat.zero_le (a^3)
  have := Nat.zero_le (a^2*y)
  have := Nat.zero_le (a*y^2)
  have := Nat.zero_le (y^3)
  have := Nat.zero_le (a^2)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (y^2)
  unfold main
  grind

end Ternary.Grebe
