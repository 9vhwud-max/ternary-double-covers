import Ternary.NardCoarseStart

/-! Delaying only shallow events of one copy. -/
namespace Ternary.NardShift
open Cycle Lift
set_option maxHeartbeats 13470000
set_option maxRecDepth 13476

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
def delay (D : Dial P) (g : P.Key → Nat) (l : Nat) : Dial P :=
  { D with f := fun x => D.f x+l*g x }

theorem times (a : Layer D T S g F e l) (p : T.live x=true)
    (t : z∈(T.give x p).extra) :
    ((delay D g l).f z=(D.f z+l*g x)+l ∧ D.f z≤D.f x+l ∧ g z=g x+1) ∨
    ((delay D g l).f z=D.f z+l*g x ∧ D.f x+e<D.f z ∧ g z=g x ∧ S z=true) := by
  rcases a.range x p z t with ⟨r,b⟩|⟨r,b,c⟩
  · exact Or.inl ⟨by simp only [delay,r,Nat.mul_succ,Nat.add_assoc],b,r⟩
  exact Or.inr ⟨by simp only [delay,r],b,r,c⟩

theorem interval (a : Layer D T S g F e l) (p : T.live x=true)
    (t : z∈(T.give x p).extra) (b : l+l≤e) (c : e≤F) :
    (delay D g l).f x < (delay D g l).f z ∧
    (delay D g l).f z ≤ (delay D g l).f x+F := by
  have r := (a.law.ranges x p).first z t
  change D.f x+l*g x<_ ∧ _≤D.f x+l*g x+F
  rcases times a p t with ⟨s,h,_⟩|⟨s,h,_⟩ <;> omega

end Ternary.NardShift
