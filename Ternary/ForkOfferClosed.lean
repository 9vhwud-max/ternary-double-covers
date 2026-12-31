import Ternary.ForkOfferFull

/-! A closed continuation with a single distinguished cell. -/
namespace Ternary.ForkOffer
open Cycle Lift
set_option maxHeartbeats 9250000
set_option maxRecDepth 9256

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
def Closed (a : Box t) (S : List (Box t)) :=
  ∃ M : List (Box t), S.length+M.length=2^t ∧
    ∀ x, hit a x+tally S x+2*tally M x=2

theorem spend {a : Box t} {L S : List (Box t)} (h : Closed a S)
    (n : 1+L.length=2^t) (u : ∀ x, hit a x+tally L x=1) : Trade a L S := by
  obtain ⟨M,m,k⟩ := h
  refine ⟨M,m.trans n.symm,?_⟩
  intro x
  have p := u x
  have q := k x
  omega

theorem exchange {a : Box t} {S W : List (Box t)} (h : Closed a S)
    (n : W.length=S.length) (u : ∀ x, tally W x=tally S x) : Closed a W := by
  obtain ⟨M,m,k⟩ := h
  refine ⟨M,by rw [n]; exact m,?_⟩
  intro x; rw [u]; exact k x

end Ternary.ForkOffer
