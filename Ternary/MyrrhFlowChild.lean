import Ternary.MyrrhSignalDial

/-! Counter increments for surviving child addresses. -/
namespace Ternary.MyrrhFlow
open Cycle Lift
set_option maxHeartbeats 12350000
set_option maxRecDepth 12356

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
theorem turnL (a : steps D.c A) (m : z∈A.extra) (y : P.Key) (R j : Nat) :
    let M := meter D k R j
    M.c (false,z,y)=M.c (false,x,y)+1 ∧
    M.f (false,z,y)+D.f x=M.f (false,x,y)+R+D.f z ∧
    M.b (false,z,y)+D.b x=M.b (false,x,y)+1+D.b z := by
  simp only [meter,Bool.false_eq_true,↓reduceIte,a z m,Nat.mul_add,Nat.mul_one]
  omega

theorem turnR (b : steps D.c B) (m : z∈B.extra) (x : P.Key) (R j : Nat) :
    let M := meter D k R j
    M.c (false,x,z)=M.c (false,x,y)+1 ∧
    M.f (false,x,z)+D.f y=M.f (false,x,y)+R+D.f z ∧
    M.b (false,x,z)+D.b y=M.b (false,x,y)+k+D.b z := by
  simp only [meter,Bool.false_eq_true,↓reduceIte,b z m,Nat.mul_add,Nat.mul_one]
  omega

end Ternary.MyrrhFlow
