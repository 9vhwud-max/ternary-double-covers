import Ternary.MyrrhTotalsOutputs

/-! The average branching estimate. -/
namespace Ternary.MyrrhFraction
open Cycle Lift
set_option maxHeartbeats 12500000
set_option maxRecDepth 12506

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
theorem bound (T : Issue P k) (x : P.Key) : (showAt T x).slots.length≤k := by
  rw [MyrrhTotals.length]
  cases T.live x <;> simp [val]

theorem mean (T : Issue P k) (e : P.keys.length≤2*score T) (v : 2*m≤k) :
    m*P.keys.length≤sumAt (fun x => (showAt T x).slots.length) P.keys := by
  rw [MyrrhTotals.total]
  calc
    _ ≤ m*(2*score T) := Nat.mul_le_mul_left _ e
    _ = 2*m*score T := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ v

end Ternary.MyrrhFraction
