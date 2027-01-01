import Ternary.MyrrhGuessLaw

/-! Additive readings on a tensor of two floors. -/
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
def join (D : Dial P) (E : Dial Q) : Dial (tensor P Q) where
  c := fun a => D.c a.1+E.c a.2
  f := fun a => D.f a.1+E.f a.2
  b := fun a => D.b a.1+E.b a.2

def west (A : Packet P k x) (w : Q.Key) : Packet (tensor P Q) k (x,w) :=
  push (GroveRoot.right P Q w) A

def east (x : P.Key) (B : Packet Q k w) : Packet (tensor P Q) k (x,w) :=
  push (GroveRoot.left P Q x) B

theorem wChange {a : (tensor P Q).Key} (m : a∈(west (Q:=Q) A w).extra) :
    a.1∈A.extra ∧ a.2=w := by
  obtain ⟨b,t,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.right P Q w) (A:=A) m
  exact ⟨t,rfl⟩

theorem eChange {B : Packet Q k w} {a : (tensor P Q).Key}
    (m : a∈(east (P:=P) x B).extra) : a.2∈B.extra ∧ a.1=x := by
  obtain ⟨b,t,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.left P Q x) (A:=B) m
  exact ⟨t,rfl⟩

end Ternary.MyrrhWidth
