import Ternary.MyrrhWidthRanges

/-! Product selection by one bit of the first key. -/
namespace Ternary.MyrrhCake
open Cycle Lift
set_option maxHeartbeats 12400000
set_option maxRecDepth 12406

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
def choose (S : P.Key → Bool) (T : Issue P k) (U : Issue Q k) :
    Issue (tensor P Q) k where
  live := fun a => if S a.1 then U.live a.2 else T.live a.1
  give := by
    intro a p
    by_cases t : S a.1=true
    · exact east (P:=P) a.1 (U.give a.2 (by simpa [t] using p))
    · exact west (Q:=Q) (T.give a.1 (by simpa [t] using p)) a.2

theorem casesOf {a : (tensor P Q).Key} (p : (choose S T U).live a=true) :
    (S a.1=false ∧ ∃ h, (choose S T U).give a p=west (Q:=Q) (T.give a.1 h) a.2) ∨
    (S a.1=true ∧ ∃ h, (choose S T U).give a p=east (P:=P) a.1 (U.give a.2 h)) := by
  cases t : S a.1
  · have h : T.live a.1=true := by simpa [choose,t] using p
    exact Or.inl ⟨rfl,h,by simp [choose,t]; rfl⟩
  · have h : U.live a.2=true := by simpa [choose,t] using p
    exact Or.inr ⟨rfl,h,by simp [choose,t]; rfl⟩

end Ternary.MyrrhCake
