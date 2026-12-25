import Ternary.MartinSide

/-! Remove the artificial centre from a suspended cover with two points. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem core (hd : 10≤d) (H : Hub L s o) (F : Routing L s f)
    (g : ∀ i, Xij L s i=0) :
    20*(d-1)*(d-3) ≤ 5*(d-3)*C L 2+2*sumT (Nuthatch.premium L s) := by
  have t := Skylark.core_demand (L:=L) (A:=net L s o) s (fun e p => net_paid H e p)
  have := trimmed H g
  have := inner_assets hd H g
  have := inner_charges hd H F g
  have u : (d-1)*(d-2)=(d-1)*(d-3)+(d-1) := by
    rw [←Nat.mul_succ,show (d-3).succ=d-2 by omega]
  rw [Nat.mul_assoc 8,u] at t
  rw [Nat.mul_assoc 20,Nat.mul_assoc 5]
  omega

theorem two_points (hd : 9≤d) (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    20*d*(d-2) ≤ 5*(d-2)*C L 2+12*C L 3 := by
  obtain ⟨x,R,hx,r3,H,z,e,s,g,ranks⟩ := Hazel.suspension h a b
  obtain ⟨j,j0,r⟩ := star H z e
  have jn : j=0 := by
    by_cases p : j=0
    · exact p
    have := r 0 (Ne.symm p); omega
  subst j
  obtain ⟨o,U⟩ := getHub H z e j0 r
  obtain ⟨f,F⟩ := routing U
  have q := Nuthatch.premium_rise R hx
  rw [r3] at q
  have k : C (Hazel.rise x R) 2 = C L 2 := by
    rw [ranks 1 (by decide),b,Nat.add_zero]
  have t := core (by omega) U F g
  rw [k,Nat.add_sub_cancel,show d+1-3=d-2 by omega] at t
  omega

theorem two_nine {A : List (Box 9)} (h : Double A) (a : C A 0=2) (b : C A 1=0) :
    1260≤35*C A 2+12*C A 3 ∧ (C A 2=23 → 39≤C A 3) ∧
    (C A 2=25 → 34≤C A 3) ∧ (C A 2=27 → 27≤C A 3) ∧
    (C A 2=29 → 22≤C A 3) ∧ (C A 2=31 → 15≤C A 3) ∧
    (C A 2=33 → 10≤C A 3) ∧ (C A 2=35 → 3≤C A 3) := by
  have := two_points (by decide) h a b
  have p := low_residue h
  rw [a,b] at p; omega

end Ternary.Martin
