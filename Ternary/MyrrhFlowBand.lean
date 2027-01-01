import Ternary.MyrrhFlowChild

/-! Signal separation and address bounds for the full fork. -/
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
theorem span (a : Range D A F) (b : Range D B F) (m : 0<j) (s : j≤R)
    {u : (node P D.c).Key} (t : u∈(fork a.next b.next).extra) :
    let M := meter D k R j
    let p : (node P D.c).Key := (false,x,y)
    M.c u=M.c p+1 ∧ M.f p<M.f u ∧ M.f u≤M.f p+(R+F) ∧
    M.b p≤M.b u ∧ M.b u+2≤M.b p+2*k ∧
    (u.1=true → M.f u=M.f p+j) ∧ (u.1=false → M.f p+R<M.f u) := by
  have e := A.pos
  rcases MyrrhCrown.moves a.next b.next t with rfl|⟨l,v,rfl⟩|⟨r,v,rfl⟩
  · have g := MyrrhSignal.crown D k R j x y
    refine ⟨g.1,?_,?_,Nat.le_of_eq g.2.2.symm,?_,fun _ => g.2.1,fun h => by cases h⟩
    all_goals dsimp only [meter] at *; omega
  · have g := turnL (D:=D) a.next v y R j
    have w := a.first l v
    have n := a.address l v
    refine ⟨g.1,?_,?_,?_,?_,(fun h => by cases h),fun _ => ?_⟩
    all_goals dsimp only [meter] at g ⊢; omega
  · have g := turnR (D:=D) b.next v x R j
    have w := b.first r v
    have n := b.address r v
    refine ⟨g.1,?_,?_,?_,?_,(fun h => by cases h),fun _ => ?_⟩
    all_goals dsimp only [meter] at g ⊢; omega

end Ternary.MyrrhFlow
