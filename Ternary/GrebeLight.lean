import Ternary.GrebeEnergy

/-! Local estimate at a light window. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
/-- Cost before restoring the term that is linear in the tilt. -/
def main (l k : Nat) := 104*l^2+416*k^2+144*k+96

theorem low (l k q u : Nat) (hk : q+u≤k) :
    117*(3*l*(116*q+12*(q+u)) + 96*(8*(k*q)+8*q) +
      88*(4*(u*(k-(q+u)))+4*u)) + 384*(344*k*l) ≤
    384*main l k + 117*(96*(13*q^2)+88*(4*(u*(q+u)))) := by
  have := congrArg (u * ·) (Nat.sub_add_cancel hk)
  have := Flag.square (39*q+11*u) (12*k+6*l+12)
  have := Flag.square (l+u) (2*k)
  have := Flag.square (4*l) (8*k+2)
  have := Flag.square (4*u) 1
  have := Flag.square l (2*k)
  have := Nat.zero_le (u*k)
  have := Nat.zero_le (u^2)
  unfold main
  grind

end Ternary.Grebe
