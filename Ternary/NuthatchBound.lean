import Ternary.NuthatchCombined

/-! Scale-invariant estimate: 12 x3 + 5 n x2 is at least 20 n squared for n = d - 1. -/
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

theorem premium_total (L : List (Box d)) (s : Fin d) :
    sumT (premium L s) ≤ 6*C L 3 := by
  have u := monoT (F:=premium L s) (G:=size3 L) (premium_le L s)
  rwa [size_total] at u

theorem small (hd : 6 ≤ d) (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    10*(d-1)*(2*d-1) ≤ 5*d*C L 2 + 12*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have t := normal_tally hd H F
  have := premium_total L s
  rw [Nat.mul_assoc 30,Nat.mul_assoc 15] at t
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]; omega

theorem uniform (hd : 8 ≤ d) (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    20*(d-1)*(d-1) ≤ 5*(d-1)*C L 2 + 12*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have t := steep_tally hd H F
  have := premium_total L s
  have z : (d-1)*C L 2 + C L 2 = d*C L 2 := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  rw [Nat.mul_assoc 60,Nat.mul_assoc 15] at t
  rw [Nat.mul_assoc 20,Nat.mul_assoc 5]; omega

theorem nine {L : List (Box 9)} (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    320 ≤ 10*C L 2 + 3*C L 3 ∧
    (C L 2=18 → 47 ≤ C L 3) ∧ (C L 2=20 → 40 ≤ C L 3) ∧
    (C L 2=22 → 35 ≤ C L 3) ∧ (C L 2=24 → 28 ≤ C L 3) ∧
    (C L 2=26 → 21 ≤ C L 3) ∧ (C L 2=28 → 14 ≤ C L 3) ∧
    (C L 2=30 → 7 ≤ C L 3) := by
  have u := uniform (by decide) h a b
  have t := low_residue h
  rw [a,b] at t
  omega

end Ternary.Nuthatch
