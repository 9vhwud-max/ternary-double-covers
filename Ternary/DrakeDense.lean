import Ternary.DrakeParabola

/-! The same quadratic majorant controls higher multiplicities. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem four_marks (l k a t : Nat) (ht : a+t≤k) :
    29*(45*l*(93*a) + 64*(100*t^2) +
      1440*(4*(a*(k-a))+a)) + 1440*(276*k*l) ≤
    1440*mainCost l k + 29*(1440*(a*a)) := by
  have ht' : t^2≤(k-a)^2 := Nat.pow_le_pow_left (by omega) 2
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have p := twice (5568*l) (11529*a+8832*y)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (a^2); have := Nat.zero_le (y^2)
  unfold mainCost
  grind

theorem many_marks (l k a t : Nat) (ht : a+t≤k) :
    29*(45*l*(64*a) + 64*(100*t^2) +
      1440*(4*(a*(k-a)))) + 1440*(276*k*l) ≤
    1440*mainCost l k := by
  have ht' : t^2≤(k-a)^2 := Nat.pow_le_pow_left (by omega) 2
  have eq : k=a+(k-a) := by omega
  generalize k-a=y at *
  subst k
  have p := twice (5568*l) (10688*a+8832*y)
  have := Nat.zero_le (a*y)
  have := Nat.zero_le (a^2); have := Nat.zero_le (y^2)
  unfold mainCost
  grind

end Ternary.Drake
