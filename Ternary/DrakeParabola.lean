import Ternary.DrakeTilt

/-! Complete the square at two marks. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
def mainCost (l k : Nat) := 87*l^2+348*k^2+232*k

theorem two_marks (l k q u : Nat) (hk : q+u≤k) :
    29*(45*l*(116*q+12*(q+u)) + 64*(180*(k*q)+168*q+100*0^2) +
      1440*(4*(u*(k-(q+u)))+4*u)) + 1440*(276*k*l) ≤
    1440*mainCost l k + 29*(64*(290*q^2)+1440*(4*(u*(q+u)))) := by
  have e := congrArg (u * ·) (Nat.add_sub_of_le hk)
  have m := twice (58*q+18*u) (9*(l+2*k))
  have p := twice (2*k) (l+u)
  have h := twice l (2*k)
  have := Nat.zero_le (u*k); have := Nat.zero_le (u*l)
  have := Nat.zero_le (u^2)
  unfold mainCost
  grind

end Ternary.Drake
