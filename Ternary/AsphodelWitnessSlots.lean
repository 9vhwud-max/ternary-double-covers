import Ternary.WhistlingduckSparse

/-! Two entries can be named without assuming different labels. -/
namespace Ternary.AsphodelWitness
open Cycle Lift
set_option maxHeartbeats 15420000
set_option maxRecDepth 15426

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
theorem two_slots {α : Type} {s : List α} (n : s.length=2) :
    ∃ a b, s=[a,b] := by
  cases s with
  | nil => contradiction
  | cons a s =>
    have t : s.length=1 := by simpa using n
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp t
    exact ⟨a,b,rfl⟩

theorem incompatible (g : Side) (h : Side) (e : 1≤diff g h) :
    omission g ≠ omission h := by
  cases g <;> cases h <;> simp [diff,omission] at *
  split at e <;> grind

end Ternary.AsphodelWitness
