import Ternary.BraidRoomIdentity

/-! A trade inside a previously exchanged list, using only the chosen zone. -/
namespace Ternary.BraidRoom
open Cycle Lift
set_option maxHeartbeats 9600000
set_option maxRecDepth 9606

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
theorem graft {a p : Box t} {b : Box r} {E U Z : List (Box t)} {H V : List (Box r)}
    (s : Trade a E (p::U)) (l : Trade b H V) (w : ForkCut.Extract Z p) :
    Trade (glue a b) (prod E [b]++prod Z H) (prod U [b]++prod [p] V) := by
  obtain ⟨M,m,c⟩ := s
  obtain ⟨N,n,g⟩ := l
  obtain ⟨I,i,d⟩ := w
  refine ⟨prod M [b]++prod [p] N++prod I H,?_,?_⟩
  · simp only [List.length_append,ForkBoard.size,List.length_singleton,Nat.mul_one,Nat.one_mul]
    exact cost m n i
  intro x
  let z := splitPoint r t x
  simp only [glue_hit,count_join,ForkBoard.amount,Greyshrike.tally_one]
  apply localCount _ (g z.2) (d z.1)
  simpa only [tally,List.map_cons,List.sum_cons] using c z.1

end Ternary.BraidRoom
