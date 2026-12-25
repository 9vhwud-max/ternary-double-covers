import Ternary.ShrikeLight

/-! The cost at four or at least six marks. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube
theorem middle (l k a n : Nat) (ha : a≤k) (hr : 3*n≤2*(k-a)^2) :
    3375*l*(91*a) + 760320*n + 103680*(4*(a*(k-a))+a) + 6652800*k*l ≤
      main l k + 103680*(a*a) := by
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have := Flag.square (5120*l) (10311*a+9856*y)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (a*a)
  have := Nat.zero_le (y*y)
  unfold main
  grind

theorem large (l k a n : Nat) (ha : a≤k) (hr : 3*n≤2*(k-a)^2) :
    3375*l*(64*a) + 760320*n + 103680*(4*(a*(k-a))) + 6652800*k*l ≤
      main l k := by
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have := Flag.square (80*l) (159*a+154*y)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (a*a)
  have := Nat.zero_le (y*y)
  unfold main
  grind

end Ternary.Shrike
