import Ternary.MyrrhCodeMerge

/-! Two live children at a zero pivot. -/
namespace Ternary.MyrrhCode
open Cycle Lift
set_option maxHeartbeats 12370000
set_option maxRecDepth 12376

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
def ready (T : Issue P k) (q : Bool × P.Key × P.Key) : Bool :=
  !q.1 && T.live q.2.1 && T.live q.2.2

theorem readyI (T : Issue P k) (t : Bool) (x y : P.Key) :
    ready T (t,x,y)=true ↔ t=false ∧ T.live x=true ∧ T.live y=true := by
  simp [ready,and_assoc]

noncomputable def candidate (u : Law D T F) : Issue (node P D.c) (2*k) where
  live := ready T
  give := by
    rintro ⟨t,x,y⟩ p
    have e := (readyI _ _ _ _).mp p
    cases t
    · exact fork (u.ranges x e.2.1).next (u.ranges y e.2.2).next
    · exact False.elim (by cases e.1)

theorem packet (u : Law D T F) (e : (candidate u).live (false,x,y)=true)
    (a : T.live x=true) (b : T.live y=true) :
    (candidate u).give (false,x,y) e=fork (u.ranges x a).next (u.ranges y b).next := by
  rfl

end Ternary.MyrrhCode
