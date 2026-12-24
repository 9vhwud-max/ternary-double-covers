import Ternary.MyrtleResidue

/-! Quadratic lower bounds, equality and congruences at nine single-axis or six point boxes. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

private theorem nine_arith (d h n t : Nat) (hd : 5 ≤ d) (even : d%2 = 0)
    (a : 1 ≤ h) (b : h ≤ 3) (q : n + h = d)
    (r : n*(3*d-(3+9/3)) + 5*((n*(3*h-9/3)+3)/4) ≤ 3*t) :
    (d-1)*(d-2) ≤ t ∧ ((d-1)*(d-2) = t → h = 1) := by
  have u : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases u with rfl|rfl|rfl
  · have e : 3*d-(3+9/3) = 3*(d-2) := by omega
    rw [e,Nat.mul_left_comm] at r
    rw [show d-1=n by omega]; omega
  · have e : 3*d-(3+9/3) = 3*n := by omega
    rw [e,Nat.mul_left_comm,Nat.mul_comm n (3*2-9/3)] at r
    rw [show d-1=n+1 by omega,show d-2=n by omega,Nat.succ_mul]; omega
  · have e : 3*d-(3+9/3) = 3*(n+1) := by omega
    rw [e,Nat.mul_left_comm,Nat.mul_comm n (3*3-9/3)] at r
    rw [show d-1=n+2 by omega,show d-2=n+1 by omega,Nat.add_mul]; omega

theorem nine {L : List (Box d)} (hd : 5 ≤ d) (h : Double L) (a : C L 0 = 0)
    (b : C L 1 = 9) (c : C L 2 = 0) :
    d%2 = 0 ∧ C L 3 % 2 = 0 ∧ (d-1)*(d-2) ≤ C L 3 ∧
    ((d-1)*(d-2) = C L 3 → axes L = 1 ∧ Design L ∧ C L 3%6 = 0) := by
  have H : Base L := ⟨h,c,by omega⟩
  have q := H.parities
  have u : d%2 = 0 := by omega
  have v : C L 3%2 = 0 := by omega
  have t := H.bound.1
  unfold demand debt at t
  rw [b] at t
  have x := H.axis_bound (H.enough hd)
  have g := partition L
  obtain ⟨z,s⟩ := nine_arith d (axes L) (blanks L) (C L 3) hd u
    (axis_lower L (by omega)) (by omega) g t
  refine ⟨u,v,z,fun e => ⟨s e,?_⟩⟩
  have r : demand L = 3 * C L 3 := by
    unfold demand
    rw [b,← e,show blanks L = d-1 by have := s e; omega,
        show 3*d-(3+9/3)=3*(d-2) by omega,Nat.mul_left_comm]
  have w := H.design r
  exact ⟨w,w.six⟩

theorem points_only {L : List (Box d)} (h : Double L) (a : C L 0 = 6)
    (b : C L 1 = 0) (c : C L 2 = 0) :
    d%2 = 1 ∧ C L 3 % 2 = 0 ∧ d*(d-1) ≤ C L 3 ∧
    (d*(d-1) = C L 3 → Design L ∧ C L 3%6 = 0) := by
  have H : Base L := ⟨h,c,by omega⟩
  have p := partition L
  have := axis_upper L
  have e : demand L = 3 * (d*(d-1)) := by
    unfold demand
    rw [b,show blanks L = d by omega,show 3*d-(3+0/3) = 3*(d-1) by omega,Nat.mul_left_comm]
  have z := H.bound.1
  have r := H.parities
  refine ⟨by omega,by omega,by omega,?_⟩
  intro q
  have w := H.design (by omega)
  exact ⟨w,w.six⟩

theorem nine_six (L : List (Box 6)) (h : Double L) (a : C L 0 = 0)
    (b : C L 1 = 9) (c : C L 2 = 0) : 22 ≤ C L 3 := by
  obtain ⟨_,p,q,r⟩ := nine (by decide) h a b c
  by_cases t : C L 3 = 20
  · have := (r t.symm).2.2; omega
  omega

theorem points_five (L : List (Box 5)) (h : Double L) (a : C L 0 = 6)
    (b : C L 1 = 0) (c : C L 2 = 0) : 22 ≤ C L 3 := by
  obtain ⟨_,p,q,r⟩ := points_only h a b c
  by_cases t : C L 3 = 20
  · have := (r t.symm).2; omega
  omega

end Ternary.Myrtle
