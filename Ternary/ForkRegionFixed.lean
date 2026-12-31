import Ternary.ForkRegionDecode

/-! Keeping good and modular zones when fixing the new coordinate. -/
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
theorem fixed {p : Seat P} (u : Good f p) (v : Clears g b) (r : Nat) :
    Good (digit f g r) (cross p (atKey Q b)) := by
  have z := (v b).mpr rfl
  constructor
  · rintro ⟨x,y⟩ h
    obtain ⟨m,n⟩ := ForkSeat.range.mp h
    have w : y=b := List.mem_singleton.mp n
    rw [ForkTrail.mul]
    simpa [ForkLetters.digit,atKey,w,z] using u.1 x m
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' k
  obtain ⟨m,n⟩ := ForkSeat.range.mp h
  obtain ⟨m',n'⟩ := ForkSeat.range.mp h'
  have a : y=b := List.mem_singleton.mp n
  have a' : y'=b := List.mem_singleton.mp n'
  simp [ForkLetters.digit,a,a',z] at k
  rw [a,a',u.2 x m x' m' k]

theorem retained {p : Seat P} (u : Modular f p) (v : Clears g b) (r : Nat) :
    Modular (digit f g r) (cross p (atKey Q b)) := by
  refine ⟨fixed u.1 v r,?_⟩
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' k
  obtain ⟨m,n⟩ := ForkSeat.range.mp h
  obtain ⟨m',n'⟩ := ForkSeat.range.mp h'
  have a : y=b := List.mem_singleton.mp n
  have a' : y'=b := List.mem_singleton.mp n'
  rw [ForkTrail.mul] at k
  simp [ForkLetters.digit,atKey,a,a',(v b).mpr rfl] at k
  rw [a,a',u.2 x m x' m' k]

end Ternary.ForkRegion
