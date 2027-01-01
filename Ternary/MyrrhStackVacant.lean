import Ternary.MyrrhCakeEqual

/-! Two signal bands for a stack of candidate rows. -/
namespace Ternary.MyrrhStack
open Cycle Lift
set_option maxHeartbeats 12410000
set_option maxRecDepth 12416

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
structure Block (D : Dial P) (T : Issue P k) (F R i : Nat) : Prop where
  law : Law D T F
  band : ∀ x p z, z∈(T.give x p).extra → D.f z≤D.f x+i ∨ D.f x+R<D.f z

structure Flag (D : Dial P) (T : Issue P k) (S : P.Key → Bool) (F R j : Nat) : Prop where
  law : Law D T F
  high : ∀ x p z, z∈(T.give x p).extra → S z=true → D.f z=D.f x+j
  low : ∀ x p z, z∈(T.give x p).extra → S z=false → D.f x+R<D.f z

theorem vacant (D : Dial P) (k F R : Nat) :
    ∃ T : Issue P k, Block D T F R 0 ∧ ∀ x, T.live x=false := by
  let T : Issue P k := ⟨fun _ => false, fun _ h => False.elim (by cases h)⟩
  exact ⟨T,⟨⟨(fun _ h => by cases h),fun _ _ _ h => by cases h⟩,
    fun _ h => by cases h⟩,fun _ => rfl⟩

end Ternary.MyrrhStack
