import Ternary.MyrrhFractionMean

/-! Nontrivial reserve moves come from a live key. -/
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
theorem inner (T : Issue P k) (e : Move (showAt T x) x y) (u : x≠y) :
    ∃ p, y∈(T.give x p).extra := by
  have b := (List.mem_cons.mp e).resolve_left (Ne.symm u)
  unfold showAt at b
  split at b
  · exact ⟨_,b⟩
  · cases b

theorem increments (a : Law D T F) (e : Move (showAt T x) x y) (u : x≠y) :
    D.c y=D.c x+1 ∧ D.f x<D.f y ∧ D.f y≤D.f x+F ∧
    D.b x≤D.b y ∧ D.b y+2≤D.b x+k := by
  obtain ⟨p,r⟩ := inner T e u
  have t := a.ranges x p
  exact ⟨t.next y r,(t.first y r).1,(t.first y r).2,t.address y r⟩

end Ternary.MyrrhFraction
