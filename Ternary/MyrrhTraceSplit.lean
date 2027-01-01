import Ternary.MyrrhFlowBand

/-! Diverging child arms are distinguished by either channel. -/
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
theorem diagonal (a : Range D A F) (b : Range D B F)
    {C : Packet P k l} {E : Packet P k v} (c : Range D C F) (e : Range D E F)
    (m : l∈A.extra) (n : y∈E.extra)
    (h : Clue (meter D k R j).b (fork a.next b.next) (fork c.next e.next)
      (false,l,y)) : False := by
  rcases h with eq|⟨i,p,q⟩
  · have u := turnL (D:=D) a.next m y R j
    have t := turnR (D:=D) e.next n l R j
    have g := a.address l m
    have s := e.address y n
    omega
  have u := (MyrrhArms.first a.next b.next m p).1
  have t := (MyrrhArms.second c.next e.next n q).1
  omega

theorem swap {A : Packet P k x} {C : Packet P k v} {f : P.Key → Nat}
    (u : Clue f A C z) : Clue f C A z := by
  rcases u with eq|⟨i,p,q⟩
  · exact Or.inl eq.symm
  exact Or.inr ⟨i,q,p⟩

end Ternary.MyrrhTrace
