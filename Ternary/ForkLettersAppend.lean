import Ternary.ForkLettersPitch

/-! The pitch used to expand an active seat. -/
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
def digit {α β : Type} (f : α → Nat) (g : β → Nat) (r : Nat)
    (z : α × β) : Nat := f z.1+r*g z.2

theorem origin {a : α} {b : β} {f : α → Nat} {g : β → Nat}
    (p : Clears f a) (q : Clears g b) (h : 0<r) : Clears (digit f g r) (a,b) := by
  rintro ⟨x,y⟩
  simp [digit,Nat.add_eq_zero_iff,Nat.mul_eq_zero,p x,q y,Nat.ne_of_gt h]

theorem first (f : α → Nat) (g : β → Nat) (r : Nat) (x : α) (y : β) :
    digit f g r (x,y)%r=f x%r := by simp [digit,Nat.add_mul_mod_self_left]

theorem limit {f : P.Key → Nat} {g : Q.Key → Nat} {p : Seat P} {q : Seat Q}
    (u : Good f p) (v : Good g q) {x : P.Key} {y : Q.Key}
    (hx : x∈p.zone) (hy : y∈q.zone) :
    digit f g p.zone.length (x,y)+4≤4*(cross p q).zone.length := by
  have w := Nat.mul_le_mul_left p.zone.length (v.1 y hy)
  rw [Nat.mul_add,Nat.mul_comm p.zone.length 4,Nat.mul_left_comm p.zone.length 4] at w
  rw [ForkTrail.mul]; unfold digit
  have t := u.1 x hx
  dsimp
  omega

end Ternary.ForkLetters
