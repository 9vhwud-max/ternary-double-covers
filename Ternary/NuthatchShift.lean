import Ternary.NuthatchRise

/-! A shifted homogeneous price via the two-point suspension. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem point_small (hd : 5 ≤ d) (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    10*d*(2*d+1) ≤ (5*d+15)*C L 2 + 12*C L 3 := by
  obtain ⟨x,R,hx,r3,H,z,e,s,_,ranks⟩ := Hazel.suspension h a b
  obtain ⟨j,j0,r⟩ := star H z e
  have jn : j=0 := by
    by_cases p : j=0
    · exact p
    have := r 0 (Ne.symm p); omega
  subst j
  obtain ⟨o,U⟩ := getHub H z e j0 r
  obtain ⟨f,F⟩ := routing U
  have q := premium_rise R hx
  rw [r3] at q
  have t := normal_tally (by omega) U F
  rw [ranks 2 (by decide),ranks 1 (by decide),b,Nat.add_zero (C L 2)] at t
  have v : 30*(d+1-1)*(2*(d+1)-1) = 30*(d*(2*d+1)) := by
    rw [Nat.add_sub_cancel,show 2*(d+1)-1 = 2*d+1 by omega,Nat.mul_assoc]
  have y : 15*(d+1)*C L 2 = 15*(d*C L 2)+15*C L 2 := by grind
  have u : (5*d+15)*C L 2 = 5*(d*C L 2)+15*C L 2 := by grind
  rw [v,y,show (2:Nat)+1=3 by rfl] at t
  rw [Nat.mul_assoc 10,u]; omega

theorem point_uniform (hd : 7 ≤ d) (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    20*d*d ≤ (5*d+10)*C L 2 + 12*C L 3 := by
  obtain ⟨x,R,hx,r3,H,z,e,s,_,ranks⟩ := Hazel.suspension h a b
  obtain ⟨j,j0,r⟩ := star H z e
  have jn : j=0 := by
    by_cases p : j=0
    · exact p
    have := r 0 (Ne.symm p); omega
  subst j
  obtain ⟨o,U⟩ := getHub H z e j0 r
  obtain ⟨f,F⟩ := routing U
  have q := premium_rise R hx
  rw [r3] at q
  have t := steep_tally (by omega) U F
  rw [ranks 2 (by decide),ranks 1 (by decide),b,Nat.add_zero (C L 2)] at t
  have y : 15*(d+1)*C L 2 = 15*(d*C L 2)+15*C L 2 := by grind
  have u : (5*d+10)*C L 2 = 5*(d*C L 2)+10*C L 2 := by grind
  rw [Nat.add_sub_cancel,Nat.mul_assoc 60,y,show (2:Nat)+1=3 by rfl] at t
  rw [Nat.mul_assoc 20,u]; omega

end Ternary.Nuthatch
