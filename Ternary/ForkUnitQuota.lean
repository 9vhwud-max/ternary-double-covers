import Ternary.ForkUnitLight

/-! A prescribed prefix of small zones. -/
namespace Ternary.ForkUnit
open Cycle Lift
set_option maxHeartbeats 9370000
set_option maxRecDepth 9376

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
theorem portion {R k : Nat} {U : List (Seat P)}
    (h : k≤(small R U).length) :
    ∃ A B : List (Seat P), A.length=k ∧ (A++B).Perm U ∧
      ∀ p∈A, p∈U ∧ p.zone.length≤R := by
  let A := (small R U).take k
  let C := (small R U).drop k
  let D := U.filter fun p => !(decide (p.zone.length≤R))
  refine ⟨A,C++D,?_,?_,?_⟩
  · simp [A,List.length_take,Nat.min_eq_left h]
  · dsimp only [A,C]
    rw [←List.append_assoc,List.take_append_drop]
    exact List.filter_append_perm _ _
  intro p m
  have e : p∈small R U := List.mem_of_mem_take m
  simpa [small] using e

theorem cost {A U : List (Seat P)} (h : A.Perm U) (x : Point P.d) :
    tally (boxes A) x=tally (boxes U) x := by
  exact List.Perm.sum_nat ((h.map Seat.live).map fun b => hit b x)

end Ternary.ForkUnit
