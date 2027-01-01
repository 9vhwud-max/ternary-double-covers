import Ternary.MyrrhCodeGate

/-! The two signal bands at the conditional gate. -/
namespace Ternary.MyrrhGuess
open Cycle Lift
set_option maxHeartbeats 12380000
set_option maxRecDepth 12386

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
open MyrrhCode (candidate)
theorem rise (u : Law D T F) (m : 0<j) (s : j≤R)
    {w z : (node P D.c).Key} {e : (candidate u).live w=true}
    (a : z∈((candidate u).give w e).extra) :
    let M := meter D k R j
    M.c z=M.c w+1 ∧ M.f w<M.f z ∧ M.f z≤M.f w+(R+F) ∧
    M.b w≤M.b z ∧ M.b z+2≤M.b w+2*k ∧
    (z.1=true → M.f z=M.f w+j) ∧ (z.1=false → M.f w+R<M.f z) := by
  rcases w with ⟨t,x,y⟩
  obtain ⟨rfl,p,q⟩ := (MyrrhCode.readyI _ _ _ _).mp e
  rw [MyrrhCode.packet u e p q] at a
  exact MyrrhFlow.span (u.ranges _ p) (u.ranges _ q) m s a

theorem fromZero (u : Law D T F) {w : (node P D.c).Key}
    (e : (candidate u).live w=true) : w.1=false :=
  ((MyrrhCode.readyI T w.1 w.2.1 w.2.2).mp e).1

end Ternary.MyrrhGuess
