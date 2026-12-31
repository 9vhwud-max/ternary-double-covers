import Ternary.BraidFieldTail

/-! Recovering the original slot of a pending occurrence. -/
namespace Ternary.BraidField
open Cycle Lift
set_option maxHeartbeats 9640000
set_option maxRecDepth 9646

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
theorem mem (p : Seat P) (z : P.Key) (Q : Floor) (y w : Q.Key) :
    (z,w)∈(hold Q y p).zone ↔ z∈p.zone ∧ w=y := by
  change (z,w)∈rect p.zone [y] ↔ _
  rw [ForkCells.member,List.mem_singleton]

theorem locate {i : Nat} {q : Seat (tensor P Q)}
    (h : (attach E y V).slots[i]?=some q) :
    ∃ p : Seat P, E.slots[i+1]?=some p ∧ q=hold Q y p := by
  rw [tail,List.getElem?_map,List.getElem?_tail] at h
  cases j : E.slots[i+1]? with
  | none => simp [j] at h
  | some p =>
    simp [j] at h
    exact ⟨p,rfl,h.symm⟩

theorem inside (e : Sound x E) (y : Q.Key) (V : Entry Q) :
    ∀ q∈(attach E y V).slots, ∀ v∈q.zone, Move (attach E y V) (x,y) v := by
  rw [tail]
  intro q j
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp j
  rintro ⟨z,w⟩ n
  obtain ⟨b,rfl⟩ := (mem p z Q y w).mp n
  exact BraidRoll.stay (e.inside p (List.mem_of_mem_tail m) z b) _ _

end Ternary.BraidField
