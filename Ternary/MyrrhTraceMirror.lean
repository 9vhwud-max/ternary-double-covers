import Ternary.MyrrhTraceSplit

/-! Agreement when both moves use the same half. -/
namespace Ternary.MyrrhTrace
open Cycle Lift
set_option maxHeartbeats 12360000
set_option maxRecDepth 12366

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
open MyrrhFlow (turnL turnR)
variable {v w l r' : P.Key}
theorem left (u : Law D T F) {p : T.live x=true} {q : T.live v=true}
    (b : Range D B F) (m : z∈(T.give x p).extra) (n : z∈(T.give v q).extra)
    (eq : (meter D k R j).f (false,x,y)=(meter D k R j).f (false,v,y))
    (h : Clue (meter D k R j).b (fork (u.ranges x p).next b.next)
      (fork (u.ranges v q).next b.next) (false,z,y)) : x=v := by
  have a := turnL (D:=D) (u.ranges x p).next m y R j
  have c := turnL (D:=D) (u.ranges v q).next n y R j
  apply u.same x v z p q m n (by omega)
  rcases h with eq|⟨i,s,t⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨i,(MyrrhArms.first _ _ m s).2,(MyrrhArms.first _ _ n t).2⟩

theorem right (u : Law D T F) {p : T.live y=true} {q : T.live v=true}
    (a : Range D A F) (m : z∈(T.give y p).extra) (n : z∈(T.give v q).extra)
    (eq : (meter D k R j).f (false,x,y)=(meter D k R j).f (false,x,v))
    (h : Clue (meter D k R j).b (fork a.next (u.ranges y p).next)
      (fork a.next (u.ranges v q).next) (false,x,z)) : y=v := by
  have b := turnR (D:=D) (u.ranges y p).next m x R j
  have c := turnR (D:=D) (u.ranges v q).next n x R j
  apply u.same y v z p q m n (by omega)
  rcases h with eq|⟨i,s,t⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨i-k,(MyrrhArms.second _ _ m s).2,(MyrrhArms.second _ _ n t).2⟩

end Ternary.MyrrhTrace
