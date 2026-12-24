import Ternary.SkylarkRates

/-! Internal rank inequalities in the original dimension, including a five-dimensional exclusion. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}
open Wagtail Nuthatch

variable {A B : Fin d → Fin d → Fin d → Nat}

theorem two_points (hd : 5 ≤ d) (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    20*d*(d-1) ≤ 5*d*C L 2+12*C L 3 ∧
    (7 ≤ d → 10*d*(2*d-3) ≤ 5*(d-1)*C L 2+12*C L 3) ∧
    (d%2=1 → C L 2=2*d+1 → 5*d*(d-2) ≤ 5+6*C L 3) := by
  obtain ⟨x,R,hx,r3,H,z,e,s,g,ranks⟩ := Hazel.suspension h a b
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
  have k : C (Hazel.rise x R) 2 = C L 2 := by
    rw [ranks 1 (by decide),b,Nat.add_zero]
  have t := tables (by omega) U F g
  rw [k,Nat.add_sub_cancel,show d+1-2=d-1 by omega] at t
  refine ⟨by have := t.1; omega,?_,?_⟩
  · intro p; have := t.2 (by omega); omega
  intro ev c
  have v := inner_odd (by omega) U F g (by omega) (by rw [k]; omega)
  rw [Nat.add_sub_cancel,show d+1-3=d-2 by omega] at v
  omega

theorem five {L : List (Box 5)} (h : Double L) (a : C L 0=2) (b : C L 1=0)
    (c : C L 2=11) : 13 ≤ C L 3 := by
  have t := (two_points (by decide) h a b).2.2 (by decide) c
  have r := Xylem.vol5 h
  omega

theorem six {L : List (Box 6)} (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    100 ≤ 5*C L 2 + 2*C L 3 ∧
    (C L 2=14 → 15 ≤ C L 3) ∧ (C L 2=16 → 10 ≤ C L 3) ∧
    (C L 2=18 → 5 ≤ C L 3) := by
  have t := (two_points (by decide) h a b).1
  omega

theorem nine {L : List (Box 9)} (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    338 ≤ 10*C L 2 + 3*C L 3 ∧
    (C L 2=19 → 53 ≤ C L 3) ∧ (C L 2=21 → 44 ≤ C L 3) ∧
    (C L 2=23 → 37 ≤ C L 3) ∧ (C L 2=25 → 30 ≤ C L 3) := by
  have t := (two_points (by decide) h a b).2.1 (by decide)
  have u := (two_points (by decide) h a b).2.2 (by decide)
  have r := low_residue h
  rw [a,b] at r
  refine ⟨by omega,?_,by omega,by omega,by omega⟩
  intro c
  have := u c
  omega

end Ternary.Skylark
