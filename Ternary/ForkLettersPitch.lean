import Ternary.ForkTrailTensor

/-! A small injective label on each individual zone. -/
namespace Ternary.ForkLetters
open Cycle Lift
set_option maxHeartbeats 9270000
set_option maxRecDepth 9276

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
def Clears {α : Type} (f : α → Nat) (a : α) := ∀ x, f x=0 ↔ x=a

def Good (f : P.Key → Nat) (p : Seat P) :=
  (∀ x∈p.zone, f x+4≤4*p.zone.length) ∧
    ∀ x∈p.zone, ∀ y∈p.zone, f x=f y → x=y

def Modular (f : P.Key → Nat) (p : Seat P) :=
  Good f p ∧ ∀ x∈p.zone, ∀ y∈p.zone, f x%p.zone.length=f y%p.zone.length → x=y

theorem single (a : P.Key) (f : P.Key → Nat) (h : Clears f a) :
    Modular f (atKey P a) := by
  have u := (h a).mpr rfl
  simp [Modular,Good,atKey,u]

theorem same {f g : P.Key → Nat} {p : Seat P} (h : Good f p)
    (e : ∀ x∈p.zone, g x=f x) : Good g p := by
  refine ⟨fun x m => by rw [e x m]; exact h.1 x m,?_⟩
  intro x m y n k
  rw [e x m,e y n] at k
  exact h.2 x m y n k

end Ternary.ForkLetters
