import Ternary.NardRangeWest

/-! The two-copy rule doubles only the shallow range. -/
namespace Ternary.NardRange
open Cycle Lift
set_option maxHeartbeats 13490000
set_option maxRecDepth 13496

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
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score)
variable {g : P.Key → Nat} {e l L M a b c m n s H : Nat}
open NardCoarse (Layer)
open NardShift (delay)
open NardGuess (either select two)
theorem merge (a : Layer D T S g F e l) (b : l+l≤e) (c : e≤F) :
    Layer (two D g l) (select S T) (either P S) (NardGuess.add P g) F e (l+l) where
  law := NardGuess.law a b c
  active := member a
  range := by
    rintro ⟨x,y⟩ p z m
    unfold select at *
    rcases casesOf p with ⟨_,h,r⟩|⟨_,h,r⟩ <;> rw [r] at m
    · exact westTime a h m
    obtain ⟨u,v⟩ := eChange m
    change z.2∈(T.give y h).extra at u
    change z.1=x at v
    simp only [NardGuess.add,two,join,v]
    rcases a.range y h _ u with ⟨t,f⟩|⟨t,f,s⟩
    · exact Or.inl ⟨by omega,by omega⟩
    exact Or.inr ⟨by omega,by omega,by simp [either,s]⟩

end Ternary.NardRange
