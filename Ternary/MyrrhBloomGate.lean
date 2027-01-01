import Ternary.MyrrhSizeRecovery

/-! A portal with an auxiliary address on the entire reserve. -/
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
structure Gate (k F m : Nat) where
  portal : Portal k F m
  count : portal.board.Key → Nat
  offset : portal.board.Key → Nat
  step : ∀ x y, Move (portal.rows x) x y → x≠y →
    count y=count x+1 ∧ offset x≤offset y ∧ offset y+2≤offset x+k
  full : ∀ x y z, Move (portal.rows x) x z → Move (portal.rows y) y z →
    portal.signal x=portal.signal y → offset x=offset y → x=y

def gate (a : Law D T F) (e : P.keys.length≤2*score T) (v : 2*m≤k) :
    Gate k (F+1) m where
  portal := {
    board := P
    signal := D.f
    rows := showAt T
    sound := real T
    short := fun _ _ t => MyrrhSize.short a t
    align := MyrrhSize.aligned a
    bound := MyrrhFraction.bound T
    mean := MyrrhFraction.mean T e v }
  count := D.c
  offset := D.b
  step := by
    intro x y c h
    have u := increments a c h
    exact ⟨u.1,u.2.2.2⟩
  full := fun _ _ _ p q f g => MyrrhSize.full a p q f g

end Ternary.MyrrhBloom
