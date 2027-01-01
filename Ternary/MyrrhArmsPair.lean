import Ternary.MyrrhCrownTree

/-! The destination of an addressed path in either arm. -/
namespace Ternary.MyrrhArms
open Cycle Lift
set_option maxHeartbeats 12330000
set_option maxRecDepth 12336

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
open MyrrhCrown (node tag left right riseL riseR fork apart steps)
variable {A : Packet P k x} {B : Packet P k y} {c : P.Key → Nat}
theorem turn (a : steps c A) (b : steps c B) {z : (node P c).Key}
    (t : route (fork a b) i z) :
    z=(true,x,y) ∨ (i<k ∧ ∃ l, route A i l ∧ z=(false,l,y)) ∨
                  (k≤i ∧ ∃ r, route B (i-k) r ∧ z=(false,x,r)) := by
  rcases MyrrhMates.branch (d:=apart A B) (t:=riseL a y) (u:=riseR x b) t with
    h|⟨w,rfl,h⟩
  · exact Or.inl h
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · obtain ⟨l,m,rfl⟩ := MyrrhPlace.reflect (e:=GroveRoot.right P P y) (A:=A) t
    exact Or.inr (Or.inl ⟨s,l,m,rfl⟩)
  obtain ⟨r,m,rfl⟩ := MyrrhPlace.reflect (e:=GroveRoot.left P P x) (A:=B) t
  exact Or.inr (Or.inr ⟨s,r,m,rfl⟩)

end Ternary.MyrrhArms
