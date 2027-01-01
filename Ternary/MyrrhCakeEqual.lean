import Ternary.MyrrhCakeRows

/-! Cancelling the fixed side in a simultaneous recovery. -/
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
theorem westEq (a : Law D T F) (E : Dial Q)
    {p : T.live x=true} {q : T.live y=true}
    {z : (tensor P Q).Key}
    (m : z∈(west (Q:=Q) (T.give x p) w).extra)
    (n : z∈(west (Q:=Q) (T.give y q) v).extra)
    (eq : (join D E).f (x,w)=(join D E).f (y,v))
    (h : Clue (join D E).b (west (Q:=Q) (T.give x p) w)
      (west (Q:=Q) (T.give y q) v) z) : (x,w)=(y,v) := by
  obtain ⟨s,rfl⟩ := wChange m
  obtain ⟨t,rfl⟩ := wChange n
  have f : D.f x=D.f y := Nat.add_right_cancel eq
  congr 1
  apply a.same x y z.1 p q s t f
  rcases h with b|⟨i,c,d⟩
  · exact Or.inl (Nat.add_right_cancel b)
  exact Or.inr ⟨i,wRoute c,wRoute d⟩

theorem eastEq (D : Dial P) (a : Law E U F)
    {p : U.live w=true} {q : U.live v=true}
    {z : (tensor P Q).Key}
    (m : z∈(east (P:=P) x (U.give w p)).extra)
    (n : z∈(east (P:=P) y (U.give v q)).extra)
    (eq : (join D E).f (x,w)=(join D E).f (y,v))
    (h : Clue (join D E).b (east (P:=P) x (U.give w p))
      (east (P:=P) y (U.give v q)) z) : (x,w)=(y,v) := by
  obtain ⟨s,rfl⟩ := eChange m
  obtain ⟨t,rfl⟩ := eChange n
  have f : E.f w=E.f v := Nat.add_left_cancel eq
  congr 1
  apply a.same w v z.2 p q s t f
  rcases h with b|⟨i,c,d⟩
  · exact Or.inl (Nat.add_left_cancel b)
  exact Or.inr ⟨i,eRoute c,eRoute d⟩

end Ternary.MyrrhCake
