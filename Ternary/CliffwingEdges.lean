import Ternary.LimetailAssignments

/-! Reduce a four-entry list to a tail of length at most one. -/
namespace Ternary.Cliffwing
open Cycle Lift
set_option maxHeartbeats 7020000
set_option maxRecDepth 7026

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing
open Waterjay
open Leafjay
open Limetail

abbrev Edge := Hue × Hue

theorem pop {a : Edge} {L : List Edge} (m : a∈L) :
    ∃ S : List Edge, L.length=S.length+1 ∧ ∀ b∈L, b=a ∨ b∈S := by
  obtain ⟨X,Y,rfl⟩ := List.mem_iff_append.mp m
  refine ⟨X++Y,by simp; omega,?_⟩
  intro b h
  simp only [List.mem_append,List.mem_cons] at *
  grind

theorem reduce (L : List Edge) (n : L.length≤4) (x y z : Hue)
    (u : (0,x)∈L) (v : (1,y)∈L) (w : (2,z)∈L) :
    ∃ a b : Hue, ∀ t∈L, t=(0,x) ∨ t=(1,y) ∨ t=(2,z) ∨ t=(a,b) := by
  obtain ⟨A,p,f⟩ := pop u
  obtain ⟨B,q,g⟩ := pop ((f _ v).resolve_left (by simp))
  obtain ⟨C,r,h⟩ := pop ((g _ ((f _ w).resolve_left (by simp))).resolve_left (by simp))
  have l : C.length≤1 := by omega
  have e : ∃ a b : Hue, ∀ t∈C, t=(a,b) := by
    cases C with
    | nil => exact ⟨0,0,by simp⟩
    | cons t T =>
      have k : T=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at l; omega)
      subst T
      exact ⟨t.1,t.2,by simp⟩
  obtain ⟨a,b,j⟩ := e
  refine ⟨a,b,?_⟩
  intro t m
  rcases f _ m with i|i
  · exact .inl i
  rcases g _ i with i|i
  · exact .inr (.inl i)
  exact .inr (.inr ((h _ i).imp_right (j _)))

end Ternary.Cliffwing
