import Ternary.LyraEqual

/-! Two integer tangents for unequal ranks. The error terms cancel before rounding. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

/-- Flexibility of the tangent coefficient on the integer lattice. -/
theorem tangent (m w e : Nat) (h : e≤16) :
    32*m*w + e*m ≤ 16*m*m+16*w*w+e*w := by
  have a := discrete w m
  have b := discrete m w
  have c : 2*m*w ≤ m*m+w*w := by grind
  have p := Nat.mul_le_mul_left e a
  obtain ⟨f,t⟩ := Nat.exists_eq_add_of_le h
  have q := Nat.mul_le_mul_left f c
  have s : e+f=16 := by omega
  have u := congrArg (fun i => i*(m*m+w*w)) s
  have j := congrArg (fun i => i*(2*m*w)) s
  grind

theorem tangent_low {p x m g e : Nat} (i : 0<x) (h : e≤16)
    (a : 16*m*g ≤ p*x + e*g) :
    96*m*g ≤ p*m + 144*g*x + 3*e*g := by
  have u := Nat.mul_le_mul_right g (tangent m (3*x) e h)
  have v := Nat.mul_le_mul_right m a
  apply Nat.le_of_mul_le_mul_right _ i
  grind

theorem tangent_high {p z m g e : Nat} (i : 0<z) (h : e≤16)
    (a : 16*m*g + e*g ≤ p*z) :
    96*m*g + 3*e*g ≤ p*m + 144*g*z := by
  have u := Nat.mul_le_mul_right g (tangent (3*z) m e h)
  have v := Nat.mul_le_mul_right m a
  apply Nat.le_of_mul_le_mul_right _ i
  grind

theorem cancel {p q r x y z m g e : Nat} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (bound : x+y+z≤m) (h : 2*e≤16)
    (a : 16*m*g ≤ p*x + e*g) (b : 16*m*g ≤ q*y + e*g)
    (c : 16*m*g + (2*e)*g ≤ r*z) : 144*g ≤ p+q+r := by
  have l := tangent_low hx (by omega) a
  have k := tangent_low hy (by omega) b
  have j := tangent_high hz h c
  have t := Nat.mul_le_mul_left (144*g) bound
  apply Nat.le_of_mul_le_mul_right _ (show 0<m by omega)
  grind

end Ternary.Lyra
