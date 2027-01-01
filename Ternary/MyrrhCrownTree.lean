import Ternary.MyrrhCrownLabel

/-! The two root motions lie in different tail factors. -/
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
variable {A : Packet P k x} {B : Packet P k y} {c : P.Key → Nat}

noncomputable def fork (a : steps c A) (b : steps c B) :
    Packet (node P c) (2*k) (false,x,y) :=
  combine (apart A B) (riseL a y) (riseR x b)

theorem width (P : Floor) (c : P.Key → Nat) : (node P c).d=P.d+P.d+1 := rfl

theorem moves (a : steps c A) (b : steps c B) {z : (node P c).Key}
    (h : z∈(fork a b).extra) :
    z=(true,x,y) ∨ (∃ l∈A.extra, z=(false,l,y)) ∨
        ∃ r∈B.extra, z=(false,x,r) := by
  rcases MyrrhMates.extra (d:=apart A B) (t:=riseL a y) (u:=riseR x b) h with
    t|⟨w,t,rfl⟩
  · exact Or.inl t
  rcases t with t|t
  · obtain ⟨l,m,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.right P P y) (A:=A) t
    exact Or.inr (Or.inl ⟨l,m,rfl⟩)
  obtain ⟨r,m,rfl⟩ := MyrrhPlace.liftExtra (e:=GroveRoot.left P P x) (A:=B) t
  exact Or.inr (Or.inr ⟨r,m,rfl⟩)

end Ternary.MyrrhCrown
