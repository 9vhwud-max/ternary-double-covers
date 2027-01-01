import Ternary.MyrrhCrownedRecovery

/-! Propagating the signal gap through the first-bit rule. -/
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
theorem prepend (a : Flag D T S F R (i+1)) (b : Block E U F R i) (s : i<R) :
    Block (join D E) (choose S T U) F R (i+1) where
  law := law a b s
  band := by
    rintro ⟨x,w⟩ p z m
    rcases casesOf p with ⟨_,h,e⟩|⟨_,h,e⟩ <;> rw [e] at m
    · obtain ⟨g,r⟩ := wChange m
      change z.1∈(T.give x h).extra at g
      change z.2=w at r
      change D.f z.1+E.f z.2≤D.f x+E.f w+(i+1) ∨
        D.f x+E.f w+R<D.f z.1+E.f z.2
      cases t : S z.1
      · have c := a.low x h z.1 g t
        rw [r]; omega
      have c := a.high x h z.1 g t
      rw [r]; omega
    · obtain ⟨g,r⟩ := eChange m
      change z.2∈(U.give w h).extra at g
      change z.1=x at r
      have c := b.band w h z.2 g
      change D.f z.1+E.f z.2≤D.f x+E.f w+(i+1) ∨
        D.f x+E.f w+R<D.f z.1+E.f z.2
      rw [r]; omega

end Ternary.MyrrhCrowned
