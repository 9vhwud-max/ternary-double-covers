import Ternary.ForkSolutionParameters

/-! An unconditional high-arity room with a common short signal. -/
namespace Ternary.ForkSolution
open Cycle Lift
set_option maxHeartbeats 9390000
set_option maxRecDepth 9396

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
open ForkProof (Room)
set_option exponentiation.threshold 1024
theorem room {h k R : Nat} (p : 2*k≤5^h) (q : 2*23^h≤(R+1)*5^h)
    (v : 0<R) :
    ∃ D : Room k (4*R+1), D.seats.length+D.rest.length=5^h := by
  obtain ⟨P,a,f,U,s,m,n⟩ := ForkParts.stationary h
  rw [←m] at p q ⊢
  rw [←n] at q
  exact ForkProof.room s p q v

theorem block : ∃ D : Room arity alphabet,
    D.seats.length+D.rest.length=5^512 :=
  room size cost positive

theorem separation : ∃ k F A : Nat, Nonempty (Room k F) ∧
    k=2*A ∧ 2≤A ∧ (8*k*F)^51≤A^100 := by
  obtain ⟨D,_⟩ := block
  exact ⟨arity,alphabet,rate,⟨D⟩,twice,ample,gap⟩

end Ternary.ForkSolution
