import Ternary.ForkMovesArithmetic

/-! Expanding one live box inside a closed continuation. -/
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
theorem replace {a : Box P.d} {p : Seat P} {U : List (Box P.d)}
    {V : List (Box Q.d)} (s : Closed a (p.live::U)) (h : Closed (Q.box b) V) :
    Closed (glue a (Q.box b)) (prod U [Q.box b]++prod [p.live] V) := by
  obtain ⟨M,m,u⟩ := s
  obtain ⟨N,n,v⟩ := h
  obtain ⟨I,i,x⟩ := ForkOffer.fill p
  obtain ⟨J,j,y⟩ := ForkOffer.fill (atKey Q b)
  refine ⟨prod M [Q.box b]++prod [p.live] N++prod I J,?_,?_⟩
  · simp only [List.length_append,ForkBoard.size,List.length_singleton,Nat.mul_one,Nat.one_mul]
    exact capacity m n i j
  intro z
  simp only [glue_hit,count_join,ForkBoard.amount,Greyshrike.tally_one]
  let d := splitPoint Q.d P.d z
  apply localCount (p:=hit p.live d.1)
  · have w := u d.1
    simpa only [tally,List.map_cons,List.sum_cons] using w
  · exact v d.2
  · exact x d.1
  · exact y d.2

end Ternary.ForkMoves
