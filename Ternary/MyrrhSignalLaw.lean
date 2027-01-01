import Ternary.MyrrhArmsChoice

/-! Two independent means to recover the originating key. -/
namespace Ternary.MyrrhSignal
open Cycle Lift
set_option maxHeartbeats 12340000
set_option maxRecDepth 12346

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
structure Dial (P : Floor) where
  c : P.Key → Nat
  f : P.Key → Nat
  b : P.Key → Nat

structure Issue (P : Floor) (k : Nat) where
  live : P.Key → Bool
  give : ∀ x, live x=true → Packet P k x

def Clue (B : P.Key → Nat) (A : Packet P k x) (C : Packet P k y) (z : P.Key) :=
  B x=B y ∨ ∃ i, route A i z ∧ route C i z

structure Range (D : Dial P) (A : Packet P k x) (F : Nat) : Prop where
  next : steps D.c A
  first : ∀ z∈A.extra, D.f x<D.f z ∧ D.f z≤D.f x+F
  address : ∀ z∈A.extra, D.b x≤D.b z ∧ D.b z+2≤D.b x+k

structure Law (D : Dial P) (T : Issue P k) (F : Nat) : Prop where
  ranges : ∀ x p, Range D (T.give x p) F
  same : ∀ x y z p q, z∈(T.give x p).extra → z∈(T.give y q).extra →
    D.f x=D.f y → Clue D.b (T.give x p) (T.give y q) z → x=y

end Ternary.MyrrhSignal
