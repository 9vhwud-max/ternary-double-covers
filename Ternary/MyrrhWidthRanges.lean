import Ternary.MyrrhWidthJoint

/-! Slot recovery and increment bounds on each side. -/
namespace Ternary.MyrrhWidth
open Cycle Lift
set_option maxHeartbeats 12390000
set_option maxRecDepth 12396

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
theorem wRoute {a : (tensor P Q).Key} (m : route (west (Q:=Q) A w) i a) :
    route A i a.1 := by
  obtain ⟨b,t,rfl⟩ := MyrrhPlace.reflect (e:=GroveRoot.right P Q w) (A:=A) m
  exact t

theorem eRoute {B : Packet Q k w} {a : (tensor P Q).Key}
    (m : route (east (P:=P) x B) i a) : route B i a.2 := by
  obtain ⟨b,t,rfl⟩ := MyrrhPlace.reflect (e:=GroveRoot.left P Q x) (A:=B) m
  exact t

theorem wRange (E : Dial Q) (h : Range D A F) (w : Q.Key) :
    Range (join D E) (west (Q:=Q) A w) F := by
  constructor <;> intro a m <;> obtain ⟨t,r⟩ := wChange m <;>
    simp only [join,r] <;>
    have g := h.next _ t <;> have q := h.first _ t <;> have b := h.address _ t <;> omega

theorem eRange (D : Dial P) {B : Packet Q k w} (h : Range E B F) (x : P.Key) :
    Range (join D E) (east (P:=P) x B) F := by
  constructor <;> intro a m <;> obtain ⟨t,r⟩ := eChange m <;>
    simp only [join,r] <;>
    have g := h.next _ t <;> have q := h.first _ t <;> have b := h.address _ t <;> omega

end Ternary.MyrrhWidth
