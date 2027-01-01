import Ternary.MyrrhStackMixed

/-! The selected row has both recovery channels. -/
namespace Ternary.MyrrhCrowned
open Cycle Lift
set_option maxHeartbeats 12420000
set_option maxRecDepth 12426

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
theorem law (a : Flag D T S F R (i+1)) (b : Block E U F R i) (s : i<R) :
    Law (join D E) (choose S T U) F where
  ranges := by
    intro x p
    rcases casesOf p with ⟨_,h,e⟩|⟨_,h,e⟩ <;> rw [e]
    · exact wRange E (a.law.ranges _ h) _
    · exact eRange D (b.law.ranges _ h) _
  same := by
    rintro ⟨x,w⟩ ⟨y,v⟩ z p q m n eq l
    rcases casesOf p with ⟨_,h,e⟩|⟨t,h,e⟩ <;> rw [e] at m l <;>
      rcases casesOf q with ⟨_,g,f⟩|⟨u,g,f⟩ <;> rw [f] at n l
    · exact westEq a.law E m n eq l
    · exact False.elim (cross a b s m n u eq)
    · exact False.elim (cross a b s n m t eq.symm)
    · exact eastEq D b.law m n eq l

end Ternary.MyrrhCrowned
