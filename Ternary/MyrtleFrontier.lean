import Ternary.MyrtleTagged
import Ternary.MyrtleNine

/-! The two intermediate rank profiles on the same frontier. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem double_centre (H : Base L) (hd : 5 ≤ d) (b : C L 1 = 6)
    (a : axes L = 2) : ∃ s, Xi L s = 3 := by
  obtain ⟨i,hi⟩ := has_blank (H.enough hd)
  apply Classical.byContradiction; intro e
  have t := sumI_mono (f := fun j => 6*loud L j) (g := Xi L) (by
    intro j
    have q : Xi L j ≠ 3 := fun u => e ⟨j,u⟩
    have := H.nonzero hi j
    unfold loud; split <;> omega)
  rw [sumI_mul,sum_Xi] at t
  unfold axes at a; omega

theorem two_points (hd : 5 ≤ d) (h : Double L) (a : C L 0 = 2)
    (b : C L 1 = 6) (c : C L 2 = 0) :
    d%2 = 1 ∧ C L 3%2 = 1 ∧ (d-1)*(d-1) + 1 ≤ C L 3 := by
  have H : Base L := ⟨h,c,by omega⟩
  have q := H.parities
  have e : d%2 = 1 := by omega
  have t : C L 3%2 = 1 := by omega
  have x := H.axis_bound (H.enough hd)
  have z := axis_lower L (by omega)
  have g := partition L
  refine ⟨e,t,?_⟩
  have p : (d-1)*(d-1) % 2 = 0 := by
    rw [Nat.mul_mod,show (d-1)%2=0 by omega]
  rcases show axes L = 1 ∨ axes L = 2 by omega with u|u
  · have w : Thick L := by
      intro j; have := axis_single u j; omega
    have v := H.bound.2 w
    unfold demand debt at v
    rw [u,b,show blanks L=d-1 by omega,show 3*d-(3+6/3)=3*(d-1)-2 by omega] at v
    have y : (d-1)*(3*(d-1)-2) + (d-1)*2 = 3*((d-1)*(d-1)) := by
      rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega),Nat.mul_left_comm]
    rw [show 3*1-6/3=1 by rfl,Nat.mul_one] at v
    rw [Nat.mul_comm _ 2] at y
    omega
  obtain ⟨s,hs⟩ := double_centre H hd b u
  obtain ⟨f,R⟩ := H.choose
  have v := R.role H s
  unfold demand debt at v
  let n := d-2
  have ne : n+2=d := by unfold n; omega
  rw [H.tag_three f s hs,u,b,show blanks L=n by omega,
    show 3*d-(3+6/3)=3*n+1 by omega,
    Nat.mul_add,Nat.mul_one,Nat.mul_left_comm n 3,Nat.mul_comm n (3*2-6/3)] at v
  have w : (d-1)*(d-1) = n*n + 2*n + 1 := by
    rw [show d-1=n+1 by omega,Nat.succ_mul,Nat.mul_succ]; omega
  omega

theorem four_points (hd : 5 ≤ d) (h : Double L) (a : C L 0 = 4)
    (b : C L 1 = 3) (c : C L 2 = 0) :
    d%2 = 0 ∧ C L 3%2 = 1 ∧
    6*((d-1)*(d-1)) + 3*(d-1) + 5 ≤ 6*C L 3 := by
  have H : Base L := ⟨h,c,by omega⟩
  have q := H.parities
  have e : d%2 = 0 := by omega
  have t : C L 3%2 = 1 := by omega
  have x := H.axis_bound (H.enough hd)
  have z := axis_lower L (by omega)
  have g := partition L
  have v := H.bound.1
  unfold demand debt at v
  rw [show axes L=1 by omega,b,show blanks L=d-1 by omega,
    show 3*d-(3+3/3)=3*(d-1)-1 by omega,Nat.mul_comm (d-1) (3*1-3/3)] at v
  have y : (d-1)*(3*(d-1)-1) + (d-1) = 3*((d-1)*(d-1)) := by
    rw [← Nat.mul_succ,show (3*(d-1)-1).succ = 3*(d-1) by omega,Nat.mul_left_comm]
  omega

end Ternary.Myrtle
