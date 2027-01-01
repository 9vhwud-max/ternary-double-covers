import Ternary.MyrrhMatesRange

/-! A weighted tail counter selects both rotations. -/
namespace Ternary.MyrrhCrown
open Cycle Lift
set_option maxHeartbeats 12320000
set_option maxRecDepth 12326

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
open MyrrhColor (mount side arm head)
open MyrrhBase (old reserve)
open MyrrhAtlas (Turns seat)
open MyrrhSeal (combine)
open MyrrhPlace (route push)
def tag (P : Floor) (c : P.Key → Nat) (q : (tensor P P).Key) :=
  c q.1+2*c q.2

def node (P : Floor) (c : P.Key → Nat) := mount (tensor P P) (tag P c)

def steps (c : P.Key → Nat) (A : Packet P k x) :=
  ∀ u∈A.extra, c u=c x+1

def left (A : Packet P k x) (y : P.Key) : Packet (tensor P P) k (x,y) :=
  push (GroveRoot.right P P y) A

def right (x : P.Key) (B : Packet P k y) : Packet (tensor P P) k (x,y) :=
  push (GroveRoot.left P P x) B

theorem apart (A : Packet P k x) (B : Packet P k y) :
    ∀ z∈(left A y).extra, z∉(right x B).extra := by
  rintro z h e
  obtain ⟨l,m,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.right P P y) (A:=A) h
  obtain ⟨r,_,q⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.left P P x) (A:=B) e
  have t : l=x := (Prod.mk.inj q.symm).1
  exact MyrrhSeed.away A m t

theorem riseL {A : Packet P k x} {c : P.Key → Nat} (a : steps c A) (y : P.Key) :
    Turns (tag P c) (left A y) (arm (tag P c (x,y)) 1) := by
  intro z h
  obtain ⟨l,m,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.right P P y) (A:=A) h
  change side (c l+2*c y) false=arm (c x+2*c y) 1
  rw [a l m,show c x+1+2*c y=c x+2*c y+1 by omega]
  rfl

theorem riseR {B : Packet P k y} {c : P.Key → Nat} (x : P.Key) (b : steps c B) :
    Turns (tag P c) (right x B) (arm (tag P c (x,y)) 2) := by
  intro z h
  obtain ⟨r,m,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.left P P x) (A:=B) h
  change side (c x+2*c r) false=arm (c x+2*c y) 2
  rw [b r m,show c x+2*(c y+1)=c x+2*c y+2 by omega]
  rfl

end Ternary.MyrrhCrown
