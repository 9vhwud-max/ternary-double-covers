import Ternary.YellowcrownPayout

/-! An independent colour class pays for the common parity on every letter. -/
namespace Ternary.Yellowcrown
open Lower Chart
set_option maxHeartbeats 4810000
set_option maxRecDepth 4816

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk

theorem independent (h : CometCore.Twice (triad A B C)) (u : ∀ p, tally A p≤1) :
    Pay (triad A B C) (2*A.length+CometInd.edges B+CometInd.edges C) := by
  have x := payout (N:=A) h (fun p => Nat.mod_eq_of_lt (by have := u p;omega))
  have g : CometInd.edges A=0 := by
    obtain ⟨Y,w,f⟩ := edge_cells A
    by_cases v : 0<Y.length
    · obtain ⟨b,t⟩ := List.exists_mem_of_length_pos v
      obtain ⟨p,y⟩ := pin b
      have m : hit b p≤tally Y p := member (fun a => hit a p) t
      have r := f p
      have := u p
      rcases (show tally A p=0 ∨ tally A p=1 by omega) with e|e <;> rw [e] at r <;> omega
    omega
  rwa [g,Nat.add_zero (2*A.length)] at x

theorem disjoint (h : CometCore.Twice (triad [a,b] B C)) (p : B.length=2)
    (q : C.length=2) (n : ¬live a b) : Pay (triad [a,b] B C) 6 := by
  have v : ∀ x, tally [a,b] x≤1 := by
    intro x
    have e : hit a x*hit b x=0 := Classical.byContradiction fun m => n ⟨x,m⟩
    change hit a x+(hit b x+0)≤1
    rcases CometCore.hitBit a x with u|u <;> rw [u] at e ⊢ <;>
      have t := CometCore.hitBit b x <;> omega
  obtain ⟨N,w,f⟩ := independent h v
  have r := (EmberLift.tight B).1
  have t := (EmberLift.tight C).1
  rw [p] at r
  rw [q] at t
  change N.length≤2*2+_+_ at w
  exact ⟨N,by omega,f⟩

end Ternary.Yellowcrown
