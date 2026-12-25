import Ternary.StiltHigh

/-! The improved third-rank bound for nine lines, with no restriction on the axes. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem nine_small (h : Double A) (a : C A 0=0)
    (b : C A 1=9) (c : C A 2=0) : 24≤C A 3 := by
  by_cases l : axes A=1
  · exact lone_nine (by decide) (by decide) h a b c l
  have H : Base A := ⟨h,c,by omega⟩
  obtain ⟨i,e⟩ := has_blank (H.enough (by decide))
  have step (j : Fin 6) : 12+2*loud A j ≤ dues A j+Xi A j := by
    have f := sheet h a j
    rw [b,c] at f
    rcases H.nonzero e j with t|t|t|t <;> rw [t] at f <;> simp [loud,t]
    · have := f.zero; omega
    · have := f.three_cost; omega
    · have := f.six_cost; omega
    · have p (k) (ne : k≠j) : Xi A k=0 := by
        have r := sum_two_le (Xi A) ne; rw [sum_Xi] at r; omega
      have q : loud A = fun k => if k=j then 1 else 0 := by
        funext k; by_cases eq : k=j
        · simp [eq,loud,t]
        simp [loud,p k eq,eq]
      exact (l (by rw [axes,q,sumI_delta])).elim
  have v := sumI_mono step
  rw [sumI_add,sumI_mul,sumI_add,sum_dues,sum_Xi,Wagtail.p_one] at v
  have u := axis_lower A (by omega)
  have := (nine (by decide) h a b c).2.1
  unfold axes at l u; omega

theorem two_active {d g n t : Nat} (hd : 12≤d) (e : t%2=0)
    (a : 2≤g) (b : g≤3) (q : n+g=d)
    (r : n*(3*d-(3+9/3))+5*((n*(3*g-9/3)+3)/4) ≤ 3*t) :
    (d-1)*(d-2)+4 ≤ t := by
  rcases show g=2 ∨ g=3 by omega with rfl|rfl
  · have y : 3*d-(3+9/3) = 3*n := by omega
    rw [y,Nat.mul_left_comm,Nat.mul_comm n (3*2-9/3)] at r
    rw [show d-1=n+1 by omega,show d-2=n by omega,Nat.succ_mul]
    have w : (n*n+n)%2=0 := by
      rw [Nat.add_mod,Nat.mul_mod]
      rcases show n%2=0 ∨ n%2=1 by omega with u|u <;> rw [u]
    omega
  have y : 3*d-(3+9/3)=3*(n+1) := by omega
  rw [y,Nat.mul_left_comm,Nat.mul_comm n (3*3-9/3)] at r
  rw [show d-1=n+2 by omega,show d-2=n+1 by omega,Nat.add_mul]
  have v : (n*(n+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    rcases show n%2=0 ∨ n%2=1 by omega with u|u <;> rw [u]
  omega

theorem nine_lines {d : Nat} {L : List (Box d)} (hd : 5≤d) (hd' : d%6=0)
    (h : Double L) (a : C L 0=0) (b : C L 1=9) (c : C L 2=0) :
    (d-1)*(d-2)+4 ≤ C L 3 := by
  by_cases s : d=6
  · subst d; exact nine_small h a b c
  by_cases l : axes L=1
  · exact lone_nine hd hd' h a b c l
  have H : Base L := ⟨h,c,by omega⟩
  have := H.axis_bound (H.enough hd)
  have := axis_lower L (by omega)
  have w := H.bound.1
  unfold demand debt at w; rw [b] at w
  exact two_active (by omega) (nine hd h a b c).2.1 (by omega) (by omega) (partition L) w

end Ternary.Stilt
