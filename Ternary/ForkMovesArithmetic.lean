import Ternary.ForkRoutesExpand

/-! Matching the cost and the double cover in a single expansion. -/
namespace Ternary.ForkMoves
open Cycle Lift
set_option maxHeartbeats 9300000
set_option maxRecDepth 9306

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
theorem capacity {u m v n i j : Nat}
    (p : u+1+m=2^t) (q : v+n=2^r) (a : 1+i=2^t) (b : 1+j=2^r) :
    u+v+(m+n+i*j)=2^(r+t) := by
  rw [Nat.pow_add,Nat.mul_comm (2^r),←a,←b,Nat.add_mul,Nat.one_mul,
    Nat.mul_add i,Nat.mul_one]
  omega

theorem localCount {a p u m b v n i j : Nat}
    (s : a+(p+u)+2*m=2) (h : b+v+2*n=2) (e : p+i=1) (k : b+j=1) :
    a*b+(u*b+p*v)+2*(m*b+p*n+i*j)=2 := by
  have hp : p=0 ∨ p=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases hp with h₁|h₁ <;> rcases hb with h₂|h₂ <;>
    simp [h₁,h₂] at e k ⊢ <;> simp [e,k] <;> omega

end Ternary.ForkMoves
