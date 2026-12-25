import Ternary.StiltBill

/-! The two excess triples are impossible in both uniform boundary problems. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

theorem obstruction (H : Base L) (z : ∀ j, Xi L j=0 ∨ Xi L j=9)
    {N : Nat} (m : N%6=2) (D : demand L = 3*N) : C L 3 ≠ N+2 := by
  intro E
  obtain ⟨f,R⟩ := H.choose
  have p := parts L
  obtain ⟨u,r⟩ := totals R H
  by_cases t : blocks L residue ≤ 4
  · have := few R H z t; omega
  obtain ⟨q,s⟩ := r (by omega)
  have e (i) : fan (table L small) i = 0 := by
    have := vertex_even L small rfl i
    have := vertex_mass L small rfl i
    have := ward_all H z f i
    have := s i
    omega
  have a := flat L small rfl
  change sumI (fan (table L small)) = _ at a
  rw [funext e,sumI_zero] at a; omega

theorem six_points (hd : d%6=5) (h : Double L) (a : C L 0=6)
    (b : C L 1=0) (c : C L 2=0) : d*(d-1)+4 ≤ C L 3 := by
  have H : Base L := ⟨h,c,by omega⟩
  have p := partition L
  have := axis_upper L
  have e : demand L = 3 * (d*(d-1)) := by
    unfold demand
    rw [b,show blanks L = d by omega,show 3*d-(3+0/3) = 3*(d-1) by omega,Nat.mul_left_comm]
  have z (i) : Xi L i = 0 ∨ Xi L i = 9 := by
    have t := sumI_ge (Xi L) i; rw [sum_Xi] at t; omega
  have m : d*(d-1)%6 = 2 := by rw [Nat.mul_mod,hd,show (d-1)%6 = 4 by omega]
  have := obstruction H z m e
  have := points_gap hd h a b c
  have := (points_only h a b c).2.1
  omega

theorem lone_nine (hd : 5 ≤ d) (hd' : d%6=0) (h : Double L) (a : C L 0=0)
    (b : C L 1=9) (c : C L 2=0) (l : axes L=1) : (d-1)*(d-2)+4 ≤ C L 3 := by
  have H : Base L := ⟨h,c,by omega⟩
  have p := partition L
  have e : demand L = 3 * ((d-1)*(d-2)) := by
    unfold demand
    rw [b,show blanks L = d-1 by omega,show 3*d-(3+9/3)=3*(d-2) by omega,Nat.mul_left_comm]
  have z (i) : Xi L i = 0 ∨ Xi L i = 9 := by rw [← b]; exact axis_single l _
  have m : (d-1)*(d-2)%6 = 2 := by
    rw [Nat.mul_mod,show (d-1)%6=5 by omega,show (d-2)%6=4 by omega]
  have := obstruction H z m e
  have := nine_gap hd hd' h a b c
  have := (nine hd h a b c).2.1
  omega

end Ternary.Stilt
