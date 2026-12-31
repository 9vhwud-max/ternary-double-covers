import Ternary.ForkUnitQuota

/-! Compressing the signal range without changing selected zones. -/
namespace Ternary.ForkProof
open Cycle Lift
set_option maxHeartbeats 9380000
set_option maxRecDepth 9386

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

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
variable {a : P.Key} {f : P.Key → Nat} {R k F : Nat}
def clip (f : α → Nat) (R : Nat) (x : α) := min (f x) (4*R)

theorem bound (f : α → Nat) (R : Nat) (x : α) : clip f R x<4*R+1 :=
  Nat.lt_succ_of_le (Nat.min_le_right _ _)

theorem origin {f : α → Nat} {a : α} (p : Clears f a) (h : 0<R) :
    Clears (clip f R) a := by
  intro x
  rw [←p]
  unfold clip
  omega

theorem save {p : Seat P} (h : Good f p) (e : p.zone.length≤R) :
    Good (clip f R) p := by
  apply ForkLetters.same h
  intro x u
  have j := h.1 x u
  exact Nat.min_eq_left (by omega)

end Ternary.ForkProof
