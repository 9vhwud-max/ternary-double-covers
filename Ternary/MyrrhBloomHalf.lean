import Ternary.MyrrhBloomGate

/-! High-arity portals with polynomial signal and large mean. -/
namespace Ternary.MyrrhBloom
open Cycle Lift
set_option maxHeartbeats 12520000
set_option maxRecDepth 12526

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
open MyrrhShelf (val score)
open GroveReady (sumAt)
open GroveStage (Short Aligned)
open GrovePath (quiet silent)
variable {m n : Nat}
open MyrrhTotals (showAt real)
open MyrrhFraction (inner increments)
open GroveBulk (Portal)
theorem obtainGate (h m : Nat) (v : 2*m≤2^h) :
    ∃ B : Gate (2^h) (h*(h+1)+1) m, B.portal.board.d+1≤(3*(h+1))^h := by
  obtain ⟨P,D,T,a,b,g⟩ := MyrrhTotals.dense h
  exact ⟨gate a (Nat.le_of_lt g) v,b⟩

theorem half (h : Nat) (p : 0<h) :
    ∃ B : Gate (2^h) (h*(h+1)+1) (2^(h-1)), B.portal.board.d+1≤(3*(h+1))^h := by
  apply obtainGate
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact Nat.le_of_eq (congrArg (2^·) (Nat.sub_add_cancel p))

end Ternary.MyrrhBloom
