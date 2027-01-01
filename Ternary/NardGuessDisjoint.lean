import Ternary.NardShiftRecover

/-! Deep motions cannot imitate a delayed change of copy. -/
namespace Ternary.NardGuess
open Cycle Lift
set_option maxHeartbeats 13480000
set_option maxRecDepth 13486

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
def select (S : P.Key → Bool) (T : Issue P k) : Issue (tensor P P) k :=
  choose (fun x => !S x) T T

def either (P : Floor) (S : P.Key → Bool) (a : (tensor P P).Key) :=
  S a.1 || S a.2

def add (P : Floor) (g : P.Key → Nat) (a : (tensor P P).Key) :=
  g a.1+g a.2

def two (D : Dial P) (g : P.Key → Nat) (l : Nat) :=
  join (delay D g l) D

theorem mixed (a : Layer D T S g F e l) (b : l+l≤e)
    {p : T.live x=true} {q : T.live y=true} {u v : P.Key} {w : (tensor P P).Key}
    (m : w∈(west (Q:=P) (T.give x p) v).extra)
    (n : w∈(east (P:=P) u (T.give y q)).extra)
    (t : (!S u)=true) (eq : (two D g l).f (x,v)=(two D g l).f (u,y)) : False := by
  obtain ⟨r,rfl⟩ := wChange m
  obtain ⟨s,rfl⟩ := eChange n
  simp only [Bool.not_eq_true'] at t
  change D.f x+l*g x+D.f w.2=(delay D g l).f w.1+D.f y at eq
  have h := (a.law.ranges _ p).first _ r
  rcases NardShift.times a p r with ⟨d,u,_⟩|⟨_,_,_,f⟩
  · rcases a.range _ q _ s with ⟨_,c⟩|⟨_,c,_⟩ <;> omega
  simp [t] at f

end Ternary.NardGuess
