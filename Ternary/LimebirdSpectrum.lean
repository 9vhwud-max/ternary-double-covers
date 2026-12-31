import Ternary.LimebirdBuild

/-! Every multiple in the interval occurs at any integral level. -/
namespace Ternary.Limebird
open Cycle Lift
set_option maxHeartbeats 6900000
set_option maxRecDepth 6906

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}
open Starjay
open Greywing

def Possible (d k m : Nat) :=
  ∃ A : List (Box d), CanonicalList A ∧ (∀ x, tally A x=k) ∧ A.length=m

theorem spectrum (d k m : Nat) :
    Possible (d+1) k m ↔ ∃ c, 3*k ≤ 2*c ∧ c ≤ 3*k ∧ m=2^d*c := by
  constructor
  · rintro ⟨A,u,h,rfl⟩
    obtain ⟨B,ws,p,_⟩ := normal (by omega) u h
    have w := p.2.2.1
    unfold weight at w
    refine ⟨2*tri B+3*plus ws+3*minus ws,by omega,by omega,?_⟩
    have y := measure p
    rw [Nat.pow_succ] at y
    grind
  rintro ⟨c,s,t,rfl⟩
  have r : ∃ b u v, k=b+u+2*v ∧ c=2*b+3*u+3*v := by
    by_cases a : 2*k≤c
    · exact ⟨3*k-c,c-2*k,0,by omega,by omega⟩
    exact ⟨2*c-3*k,0,2*k-c,by omega,by omega⟩
  obtain ⟨b,u,v,rfl,rfl⟩ := r
  exact exhibit d b u v

theorem minimum (d k : Nat) :
    Possible (d+1) k (2^d*((3*k+1)/2)) ∧
      ∀ m, Possible (d+1) k m → 2^d*((3*k+1)/2) ≤ m := by
  refine ⟨(spectrum _ _ _).mpr ⟨(3*k+1)/2,by omega,by omega,rfl⟩,?_⟩
  intro m h
  obtain ⟨c,p,_,rfl⟩ := (spectrum _ _ _).mp h
  exact Nat.mul_le_mul_left _ (by omega)

theorem four (d m : Nat) :
    Possible (d+1) 2 m ↔ m=2^d*3 ∨ m=2^d*4 ∨ m=2^d*5 ∨ m=2^d*6 := by
  rw [spectrum]
  constructor
  · rintro ⟨c,p,q,rfl⟩
    have h : c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> simp
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨3,by decide,by decide,rfl⟩
  · exact ⟨4,by decide,by decide,rfl⟩
  · exact ⟨5,by decide,by decide,rfl⟩
  · exact ⟨6,by decide,by decide,rfl⟩

end Ternary.Limebird
