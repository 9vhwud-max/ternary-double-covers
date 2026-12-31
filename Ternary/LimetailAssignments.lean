import Ternary.LimetailMatrix

/-! All assignments of four edges onto two full tag alphabets. -/
namespace Ternary.Limetail
open Cycle Lift
set_option maxHeartbeats 7010000
set_option maxRecDepth 7016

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

def works (x y z a b : Hue) (p : Match) : Prop :=
  x≠banned p 0 ∧ y≠banned p 1 ∧ z≠banned p 2 ∧ b≠banned p a

instance worksDec (x y z a b : Hue) (p : Match) : Decidable (works x y z a b p) := by
  unfold works
  infer_instance

theorem six (x y z a b : Hue) (f : ∀ i : Hue, i=x ∨ i=y ∨ i=z ∨ i=b) :
    works x y z a b (0,1,2) ∨ works x y z a b (0,2,1) ∨
    works x y z a b (1,0,2) ∨ works x y z a b (1,2,0) ∨
    works x y z a b (2,0,1) ∨ works x y z a b (2,1,0) := by
  revert x y z a b
  decide +kernel

theorem inject (x y z a b : Hue) (f : ∀ i : Hue, i=x ∨ i=y ∨ i=z ∨ i=b) :
    ∃ p, distinct p ∧ works x y z a b p := by
  rcases six x y z a b f with h|h|h|h|h|h
  · exact ⟨(0,1,2),by unfold distinct; decide,h⟩
  · exact ⟨(0,2,1),by unfold distinct; decide,h⟩
  · exact ⟨(1,0,2),by unfold distinct; decide,h⟩
  · exact ⟨(1,2,0),by unfold distinct; decide,h⟩
  · exact ⟨(2,0,1),by unfold distinct; decide,h⟩
  · exact ⟨(2,1,0),by unfold distinct; decide,h⟩

end Ternary.Limetail
