import Ternary.NunbirdTop

/-! Aggregate projection capacities and a strict version. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

/-- Aggregate counts by number of letter tests. If active, force losses
at level two, and also level three in the absence of a full-pattern coin. -/
def Ledger (f : Signal 3) (n : Nat) (active : Prop) :=
  ∃ a l r q : Nat, a+l+r+q≤n ∧
    zeroes f≤a ∧ ones f≤3*a+2*l ∧ twos f≤3*a+4*l+6*r ∧
    threes f≤a+2*l+6*r+18*q ∧
    (active → twos f<3*a+4*l+6*r ∧ (q=0 → threes f<a+2*l+6*r))

theorem ledger_add {f g : Signal 3} {m n : Nat} {b c : Prop}
    (u : Ledger f m b) (v : Ledger g n c) :
    Ledger (fun w => f w+g w) (m+n) (b ∨ c) := by
  obtain ⟨a,l,r,q,y,e,s,h,i,k⟩ := u
  obtain ⟨j,z,x,p,t,d,o,w,ℓ,g'⟩ := v
  have t₀ : zeroes (fun w => f w+g w)=zeroes f+zeroes g := sum_plus t0 _ _
  have t₁ : ones (fun w => f w+g w)=ones f+ones g := by
    simp only [ones,sum_plus];omega
  have t₂ : twos (fun w => f w+g w)=twos f+twos g := by
    simp only [twos,sum_plus];omega
  have t₃ : threes (fun w => f w+g w)=threes f+threes g := sum_plus t7 _ _
  refine ⟨a+j,l+z,r+x,q+p,by omega,by omega,by omega,by omega,by omega,?_⟩
  rintro (u|u)
  · obtain ⟨r₁,r₂⟩ := k u
    exact ⟨by omega,fun f => by have := r₂ (by omega);omega⟩
  obtain ⟨r₁,r₂⟩ := g' u
  exact ⟨by omega,fun f => by have := r₂ (by omega);omega⟩

theorem ledger_empty : Ledger (fun _ => 0) 0 False := by
  refine ⟨0,0,0,0,Nat.le_refl _,?_,?_,?_,?_,False.elim⟩ <;>
    simp [zeroes,ones,twos,threes,sum_unit]

end Ternary.Nunbird
