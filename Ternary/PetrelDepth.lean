import Ternary.PetrelSolo

/-! The depth gain for every six-dimensional cover with no points and five lines. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem ten_prices (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=10) :
    600≤sumCuts price A ∧ 475≤sumCuts premium A := by
  obtain ⟨s,y⟩ := find_odd (Xi A) (by rw [sum_Xi,b])
  have n := Xi_no_one h a s
  by_cases e : ∃ r, r≠s ∧ 0<Xi A r
  · obtain ⟨r,rs,x⟩ := e
    have := Xi_no_one h a r
    have t := sum_two_le (Xi A) rs; rw [sum_Xi,b] at t
    have u : Xi A r=2 := by omega
    have v : Xi A s=3 := by omega
    have z (i) (ir : i≠r) (is' : i≠s) : Xi A i=0 := by
      have g := sum_three_le (Xi A) ir is' rs
      rw [sum_Xi,b] at g; omega
    have F : Twin A r s := ⟨h,a,b,c,rs,u,v,z⟩
    have := twin_prices h a rs u v z 3 F.budget
    omega
  have p (i) (is' : i≠s) : Xi A i=0 := by
    have : ¬0<Xi A i := fun x => e ⟨i,is',x⟩
    omega
  have g (i) : Xi A i=Xi A s*(if i=s then 1 else 0) := by
    by_cases r : i=s
    · simp [r]
    simp [r,p i r]
  have q := sum_Xi A
  rw [funext g,sumI_mul,sumI_delta,Nat.mul_one,b] at q
  exact solo_prices h a b c q p

theorem at_ten (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=10) :
    14≤C A 3 ∧ 235≤9*C A 3+4*C A 4 := by
  have := ten_prices h a b c
  have := rates h
  have := mod32 h
  omega

theorem depth (h : Double A) (a : C A 0=0) (b : C A 1=5) :
    Skylark.W A+23≤10*A.length := by
  have p := bands h
  unfold Bands at p
  have q := six h
  have r := mod32 h
  have g := Skylark.depth_identity h
  unfold Skylark.phi at g
  by_cases u : C A 2=8
  · have := at_eight h a b u; omega
  by_cases v : C A 2=10
  · have := at_ten h a b v; omega
  omega

end Ternary.Petrel
