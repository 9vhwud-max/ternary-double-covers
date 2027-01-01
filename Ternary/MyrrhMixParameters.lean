import Ternary.MyrrhReadLoss

/-! Width and failure numerators under iteration. -/
namespace Ternary.MyrrhMix
open Cycle Lift
set_option maxHeartbeats 12480000
set_option maxRecDepth 12486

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
variable {E : Dial Q} {U : Issue Q k} {w v u : Q.Key}
open MyrrhWidth (west east wRoute eRoute wRange eRange wChange eChange join)
variable {S : P.Key → Bool}
open MyrrhCake (choose casesOf westEq eastEq)
open MyrrhStack (Flag Block cross)
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score pair rows)
open MyrrhTraceback (count putSize)
open MyrrhPrefix (Audit series)
variable {a b c m n L H : Nat}
open MyrrhRead (loss mass)
theorem space (p : 0<R) (v : d+1≤(3*R)^h) :
    R*(d+d+1)+1≤(3*R)^(h+1) := by
  rw [Nat.pow_succ,Nat.mul_comm ((3*R)^h),Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left R v))
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem rate (h : Nat) : 2*(2^h-1)+1=2^(h+1)-1 := by
  have e : 0<2^h := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

end Ternary.MyrrhMix
