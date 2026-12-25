import Ternary.Flag

/-! Two endpoints for unused tickets and two sides of the degree threshold. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube
theorem booked (l k q u : Nat) :
    3375*l*(128*q+20*u) + 770688*(k*q) + 44800*k*(3*q-2*k) +
      414720*(u*k) + 6652800*k*l ≤
    1728000*(l^2+4*k^2) + 1296000*q^2 + 829440*(u*(q+u)) := by
  have := Flag.square (1280*l) (160*q+25*u+2464*k)
  have := Nat.zero_le (k*k)
  have := Nat.zero_le (u*u)
  have := Nat.zero_le (u*k)
  rcases Nat.le_total (3*q) (2*k) with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    have := Flag.square (188000*q+60815*u) (118688*k)
    have := Flag.square (50*u) k
    grind
  · have := congrArg (k * ·) (Nat.sub_add_cancel h)
    have := Flag.square (1692000*q+547335*u) (1157792*k)
    grind

theorem unpaid (l k q u : Nat) :
    3375*l*(20*u) + 770688*(k*q) + 1612800*q*k + 44800*k*(3*q-2*k) +
      414720*(u*k) + 6652800*k*l ≤
    1728000*(l^2+4*k^2) + 1612800*q*q + 1296000*q^2 + 829440*(u*(q+u)) := by
  have := Flag.square (1280*l) (25*u+2464*k)
  have := Nat.zero_le (k*k)
  have := Nat.zero_le (u*u)
  have := Nat.zero_le (u*k)
  rcases Nat.le_total (3*q) (2*k) with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    have := Flag.square (5050*q+720*u) (2069*k)
    have := Flag.square (7*u) k
    grind
  · have := congrArg (k * ·) (Nat.sub_add_cancel h)
    have := Flag.square (15150*q+2160*u) (6557*k)
    have := Flag.square (8*u) k
    grind

def main (l k : Nat) := 1728000*(l^2+4*k^2)+950400*k

/-- Either all or none of the triangles spend a ticket at the extreme
of this linear estimate; no homogeneity of the box ranks is presumed. -/
theorem low (l k q u p t : Nat) (hk : q+u≤k) (hp : p+t=q) :
    3375*l*(128*p+20*u) + 770688*(k*q) + 1612800*t*(k-q) +
      44800*k*(3*q-2*k) + 882144*q +
      103680*(4*(u*(k-(q+u)))+4*u) + 6652800*k*l ≤
    main l k + 1296000*q^2 + 103680*(4*(u*(q+u))) := by
  have := congrArg (u * ·) (Nat.sub_add_cancel hk)
  have := congrArg (t * ·) (Nat.sub_add_cancel (show q≤k by omega))
  have := congrArg (l * ·) hp
  have := congrArg (k * ·) hp
  have := congrArg (q * ·) hp
  unfold main
  rcases Nat.le_total (1612800*k) (1612800*q+432000*l) with h|h
  · have := Nat.mul_le_mul_left t h
    have := booked l k q u
    grind
  · have := Nat.mul_le_mul_left p h
    have := unpaid l k q u
    grind

end Ternary.Shrike
