import Ternary.LyraRatio

/-! Discrete convexity at the two surrounding integer arguments. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

variable (s : Scheme) {a b c x y z : Nat}

/-- At integer arguments there is no input strictly between v and v+1. -/
theorem discrete (v x : Nat) : (2*v+1)*x ≤ v*(v+1)+x*x := by
  rcases Nat.lt_or_ge v x with l|h
  · obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show v+1≤x by omega)
    have e : (2*v+1)*x + i*(i+1) = v*(v+1)+x*x := by grind
    exact Nat.le.intro e
  · obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le h
    have e : (2*v+1)*x + i*(i+1) = v*(v+1)+x*x := by grind
    exact Nat.le.intro e

private theorem compare (h : a≤b) (i : 0<x) (j : x≤b) :
    72*s.g*v a*(v a+1) ≤ pay s b x*x*den a := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact s.admissible _ _ i j
  have u := weak_pay s i j
  have t : 72*v a*(v a+1) ≤ 8*(2*a+1)*den a := by
    rw [chord]; omega
  have k := Nat.mul_le_mul_right s.g t
  have g := Nat.mul_le_mul_right s.g (show 8*(2*a+1) ≤ 16*b+4 by omega)
  have m := Nat.mul_le_mul_right (den a) (Nat.le_trans g u)
  grind

theorem chord_pay (h : a≤b) (i : 0<x) (j : x≤b) :
    72*s.g*(2*v a+1) ≤ pay s b x*den a + 72*s.g*x := by
  have d := Nat.mul_le_mul_left (72*s.g) (discrete (v a) x)
  have e := compare s h i j
  apply Nat.le_of_mul_le_mul_right _ i
  grind

def bill (s : Scheme) (a b c x y z : Nat) :=
  pay s a x + pay s b x + (pay s a y + pay s c y) + (pay s b z + pay s c z)

/-- The two least ranks can coincide. In that case pay with the
secant joining the two central consecutive integers. -/
theorem same (h : a≤c) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (ix : x≤a) (iy : y≤a) (iz : z≤a) (r : x+y+z≤a+a+1) :
    144*s.g ≤ bill s a a c x y z := by
  have x₁ := chord_pay s (Nat.le_refl _) hx ix
  have y₁ := chord_pay s (Nat.le_refl _) hy iy
  have y₂ := chord_pay s h hy (Nat.le_trans iy h)
  have z₁ := chord_pay s (Nat.le_refl _) hz iz
  have z₂ := chord_pay s h hz (Nat.le_trans iz h)
  have eq : x+y+z+den a ≤ 3*(2*v a+1) := by
    have := decompose a
    unfold den; omega
  have u := Nat.mul_le_mul_left (144*s.g) eq
  unfold bill
  apply Nat.le_of_mul_le_mul_right _ (pos a)
  grind

end Ternary.Lyra
