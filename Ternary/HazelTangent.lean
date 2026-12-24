import Ternary.HazelPrimitive

/-! Linear stability prices at each of the two extremal profiles. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def Admissible (n l : Nat) : Prop :=
  15*(n-1) ≤ rate n l + 20 ∧ (n % 2 = 1 ∨ 20*(n-1) ≤ rate n l + 15)

theorem twin_tangent (h : Double L) (a : C L 0 = 2) (b : C L 1 = 0) (l : Nat) :
    5*d*d + rate d l * (2*d) ≤ 6*C L 3 + rate d l * C L 2 + 10*d := by
  obtain ⟨r,u⟩ := shifted_square h a b
  let x := C L 2 - 2*d
  have e : C L 2 = 2*d+x := by unfold x; omega
  have t : d*d ≤ (3*d - C L 2)^2 + 2*d*x := by
    let y := 3*d - C L 2
    have p : d*d ≤ (y+x)*d := Nat.mul_le_mul_right d (by unfold y; omega)
    have q : y*d ≤ y*(y+x) := Nat.mul_le_mul_left y (by unfold y; omega)
    have w : y*x ≤ d*x := Nat.mul_le_mul_right x (by unfold y; omega)
    rw [Nat.add_mul,Nat.mul_comm x d] at p
    rw [Nat.mul_add] at q
    rw [Nat.pow_two,Nat.mul_assoc]; unfold y at *; omega
  have z : rate d l * C L 2 = rate d l * (2*d) + 5*(2*(d*x)) + 5*x + l*x := by
    rw [e]; unfold rate; grind
  rw [Nat.mul_assoc 2] at t
  rw [Nat.mul_assoc 5]
  omega

theorem quadratic_tail (u x K : Nat) (k0 : 5*u ≤ K) (k : 15*u ≤ K+20) (h : 2 ≤ x) :
    5*u*u ≤ 5*((u-x)*(u-x-2)) + K*x := by
  by_cases c : u ≤ x
  · have := Nat.mul_le_mul k0 c; omega
  let y := u-x
  have e : u=y+x := by unfold y; omega
  have t : 5*(y*y) ≤ 5*(y*(y-2))+10*y := by
    have q : y*y ≤ y*(y-2+2) := Nat.mul_le_mul_left y (by omega)
    rw [Nat.mul_add,Nat.mul_two] at q; omega
  have p := Nat.mul_le_mul_right x k
  have q := Nat.mul_le_mul_right (5*(u+x)) h
  have eq : 5*u*u + 10*y + 20*x + x*(5*(u+x)) =
      5*(y*y) + 15*u*x + 2*(5*(u+x)) := by rw [e]; grind
  rw [Nat.add_mul,Nat.mul_comm 20] at p
  rw [show u-x=y by rfl]; omega

theorem star_tangent (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    {l : Nat} (ok : Admissible d l) :
    5*(d-1)*(d-1) + rate d l * (2*(d-1)) ≤ 6*C L 3 + rate d l * C L 2 := by
  obtain ⟨s,p,q⟩ := star h a b
  have m := (matching_bound h a p q).1
  let u := d-1
  let x := C L 2 - 2*u
  have e : C L 2 = 2*u+x := by unfold x u; omega
  have z : rate d l * C L 2 = rate d l * (2*u) + rate d l*x := by rw [e,Nat.mul_add]
  change 5*u*u + rate d l * (2*u) ≤ _
  by_cases eq : x=0
  · have t := quadratic h a b (show C L 2 = 2*(d-1) by rw [e,eq,Nat.add_zero])
    rw [z,eq,Nat.mul_zero]
    change 5*u^2 ≤ 6*C L 3 at t
    rw [Nat.pow_two] at t
    rw [Nat.mul_assoc 5]; omega
  have t := stability h a b
  rw [show 3*(d-1)-C L 2=u-x by unfold u at *; omega] at t
  rcases ok with ⟨lo,odd⟩
  by_cases eq1 : x=1
  · have k : 20*u ≤ rate d l + 15 := by
      rcases odd with y|y
      · have f := low_residue h
        have g := parity3 d
        split at g <;> omega
      exact y
    rw [z,eq1,Nat.mul_one]
    rw [eq1] at t
    have r : 5*u*u ≤ 5*((u-1)*(u-1-2))+20*u-15 := by
      by_cases m : 3 ≤ u
      · let v := u-3
        rw [show u = v+3 by unfold v; omega,show v+3-1 = v+2 by omega,Nat.add_sub_cancel]
        have p : 5*(v+3)*(v+3)+15 = 5*((v+2)*v)+20*(v+3) := by grind
        omega
      rcases show u=0 ∨ u=1 ∨ u=2 by omega with h|h|h <;> rw [h] <;> decide
    omega
  have p := quadratic_tail u x (rate d l) (by unfold rate u; omega) lo (by omega)
  omega

end Ternary.Hazel
