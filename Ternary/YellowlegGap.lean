import Ternary.YellowlegSymmetry

/-! First and second Poincare inequalities by induction on dimension. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

/-- Ordinary Poincare on the Boolean cube, with the denominator cleared. -/
theorem poincare (f : Field d) :
    4*2^d*level f ≤ 4*mag (center f) + 2^d*edges f := by
  induction d with
  | zero =>
    have e : center f = f () := by
      change (total [()] (fun x => (f x).1),total [()] (fun x => (f x).2)) = f ()
      simp [total]
    rw [e]
    have u : level f = mag (f ()) := by
      change total [()] (fun x => mag (f x)) = mag (f ())
      simp [total]
    simp [u,edges]
  | succ d ih =>
    have a := ih (evenPart f)
    have b := congrArg ((4*2^d)*·) (split_level f)
    have c := congrArg ((2^d)*·) (split_edges f)
    have z := Nat.zero_le (2^d * edges (oddPart f))
    rw [split_center,Nat.pow_succ]
    grind

/-- The antipodal symmetry removes the linear level and doubles the gap. -/
theorem twice_gap {f : Field d} (h : Invariant f) :
    8*2^d*level f ≤ 8*mag (center f) + 2^d*edges f := by
  induction d with
  | zero =>
    have e : center f = f () := by
      change (total [()] (fun x => (f x).1),total [()] (fun x => (f x).2)) = f ()
      simp [total]
    rw [e]
    have u : level f = mag (f ()) := by
      change total [()] (fun x => mag (f x)) = mag (f ())
      simp [total]
    simp [u,edges]
  | succ d ih =>
    have a := ih (inv_part h)
    have b := congrArg ((8*2^d)*·) (split_level f)
    have c := congrArg ((2^d)*·) (split_edges f)
    have z := poincare (oddPart f)
    rw [odd_center h] at z
    rw [split_center,Nat.pow_succ]
    grind

def absF (f : Field d) : Field d := fun x => (gap (f x),0)

theorem abs_level (f : Field d) : level (absF f) = level f := by
  simp [level,absF,mag,gap]

theorem abs_edges (f : Field d) : edges (absF f) ≤ edges f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    simp only [edges]
    apply Nat.add_le_add (Nat.add_le_add (ih (cutF f false)) (ih (cutF f true)))
    apply Nat.mul_le_mul_left
    apply total_le
    intro x _
    exact distance (f (false,x)) (f (true,x))

theorem abs_energy {f : Field d} (h : Invariant (absF f)) (Q : Nat)
    (a : level f = 2^d*Q) (b : edges f = 4*2^d*Q) :
    2^d*2^d*Q ≤ 2*mag (center (absF f)) := by
  have x := twice_gap h
  rw [abs_level,a] at x
  have z := Nat.mul_le_mul_left (2^d) (abs_edges f)
  rw [b] at z
  grind

end Ternary.Yellowleg
