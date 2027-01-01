import Ternary.NardGuessDecode

/-! The delayed part preserves the two time ranges. -/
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
theorem member (a : Layer D T S g F e l)
    (w : (tensor P P).Key) (p : (select S T).live w=true) : either P S w=true := by
  rcases w with ⟨x,y⟩
  cases h : S x
  · have q : T.live y=true := by simpa [select,choose,h] using p
    simp [either,a.active y q]
  simp [either,h]

theorem westTime (a : Layer D T S g F e l) (p : T.live x=true)
    {w : (tensor P P).Key} (m : w∈(west (Q:=P) (T.give x p) y).extra) :
    let C := two D g l
    let B := NardGuess.add P g
    (B w=B (x,y)+1 ∧ C.f w≤C.f (x,y)+(l+l)) ∨
    (B w=B (x,y) ∧ C.f (x,y)+e<C.f w ∧ either P S w=true) := by
  obtain ⟨r,rfl⟩ := wChange m
  change (g w.1+g w.2=g x+g w.2+1 ∧ (delay D g l).f w.1+D.f w.2≤
    D.f x+l*g x+D.f w.2+(l+l)) ∨
    (g w.1+g w.2=g x+g w.2 ∧ D.f x+l*g x+D.f w.2+e<(delay D g l).f w.1+D.f w.2 ∧ _)
  rcases NardShift.times a p r with ⟨u,v,t⟩|⟨u,v,t,f⟩
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨by omega,by omega,by simp [either,f]⟩

end Ternary.NardRange
