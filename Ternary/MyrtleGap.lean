import Ternary.MyrtleFrontier

/-! Dimension-uniform gaps when divisibility rules out the required triple system. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem nine_gap (hd : 5 ≤ d) (hd' : d%6 = 0) (h : Double L)
    (a : C L 0 = 0) (b : C L 1 = 9) (c : C L 2 = 0) :
    (d-1)*(d-2)+2 ≤ C L 3 := by
  obtain ⟨_,p,q,r⟩ := nine hd h a b c
  have z : (d-1)*(d-2)%6 = 2 := by
    rw [Nat.mul_mod,show (d-1)%6 = 5 by omega,show (d-2)%6 = 4 by omega]
  by_cases t : (d-1)*(d-2) = C L 3
  · have := (r t).2.2; omega
  omega

theorem points_gap (hd : d%6 = 5) (h : Double L) (a : C L 0 = 6)
    (b : C L 1 = 0) (c : C L 2 = 0) : d*(d-1)+2 ≤ C L 3 := by
  obtain ⟨_,p,q,r⟩ := points_only h a b c
  have z : d*(d-1)%6 = 2 := by
    rw [Nat.mul_mod,hd,show (d-1)%6 = 4 by omega]
  by_cases t : d*(d-1) = C L 3
  · have := (r t).2; omega
  omega

/-- A uniform third-rank lower bound, including the intermediate point counts. -/
theorem frontier (hd : 5 ≤ d) (h : Double L)
    (p : 3*C L 0 + 2*C L 1 = 18) (c : C L 2 = 0) :
    (d-1)*(d-2) ≤ C L 3 ∧
    ((d-1)*(d-2) = C L 3 → C L 0 = 0 ∧ C L 1 = 9 ∧ axes L = 1 ∧ Design L) := by
  have H : Base L := ⟨h,c,p⟩
  rcases H.parities with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩
  · obtain ⟨_,_,u,r⟩ := nine hd h a b c
    exact ⟨u, fun t => ⟨a,b,(r t).1,(r t).2.1⟩⟩
  · have := (two_points hd h a b c).2.2
    have := Nat.mul_le_mul_left (d-1) (show d-2 ≤ d-1 by omega)
    omega
  · have := (four_points hd h a b c).2.2
    have := Nat.mul_le_mul_left (d-1) (show d-2 ≤ d-1 by omega)
    omega
  have := (points_only h a b c).2.2.1
  have y : d*(d-1) = (d-1)*(d-2) + (d-1)*2 := by
    rw [← Nat.left_distrib,show d-2+2=d by omega,Nat.mul_comm]
  omega

end Ternary.Myrtle
