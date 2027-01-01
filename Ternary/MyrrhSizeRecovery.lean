import Ternary.MyrrhSizeShort

/-! Full-reserve and fixed-slot recovery on the same floor. -/
namespace Ternary.MyrrhSize
open Cycle Lift
set_option maxHeartbeats 12510000
set_option maxRecDepth 12516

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
theorem full (a : Law D T F) (m : Move (showAt T x) x z)
    (n : Move (showAt T y) y z) (eq : D.f x=D.f y) (b : D.b x=D.b y) : x=y := by
  rcases both a m n eq with t|⟨p,q⟩
  · exact t
  obtain ⟨g,h⟩ := inner T m p
  obtain ⟨l,r⟩ := inner T n q
  exact a.same x y z g l h r eq (Or.inl b)

theorem aligned (a : Law D T F) : Aligned D.f (showAt T) := by
  intro x y i p q u v z s t eq
  have m := (real T x).inside p (List.mem_of_getElem? u) z s
  have n := (real T y).inside q (List.mem_of_getElem? v) z t
  rcases both a m n eq with h|⟨c,d⟩
  · exact h
  obtain ⟨g,h⟩ := inner T m c
  obtain ⟨l,r⟩ := inner T n d
  apply a.same x y z g l h r eq
  simp only [showAt,g,l,↓reduceDIte,MyrrhSeed.row] at u v
  exact Or.inr ⟨i,⟨p,u,s⟩,⟨q,v,t⟩⟩

end Ternary.MyrrhSize
