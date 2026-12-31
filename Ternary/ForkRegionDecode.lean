import Ternary.ForkLettersAppend

/-! The left residue distinguishes the first coordinate of a graft. -/
namespace Ternary.ForkRegion
open Cycle Lift
set_option maxHeartbeats 9280000
set_option maxRecDepth 9286

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)
open ForkLetters (Clears Good Modular digit)
variable {f : P.Key → Nat} {g : Q.Key → Nat} {b : Q.Key}
theorem decode {p : Seat P} {q : Seat Q} (u : Modular f p) (v : Good g q) :
    Good (digit f g p.zone.length) (cross p q) := by
  constructor
  · rintro ⟨x,y⟩ h
    have a := ForkSeat.range.mp h
    exact ForkLetters.limit u.1 v a.1 a.2
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' s
  have a := ForkSeat.range.mp h
  have a' := ForkSeat.range.mp h'
  have n := congrArg (fun z => z%p.zone.length) s
  simp only [ForkLetters.first] at n
  have e := u.2 x a.1 x' a'.1 n
  subst x'
  have j : p.zone.length*g y=p.zone.length*g y' := Nat.add_left_cancel s
  rw [v.2 y a.2 y' a'.2 (Nat.eq_of_mul_eq_mul_left (ForkTrail.positive p) j)]

end Ternary.ForkRegion
