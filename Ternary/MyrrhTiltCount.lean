import Ternary.MyrrhAtlasChart

/-! Splitting a charged pair and lifting two independent trades. -/
namespace Ternary.MyrrhTilt
open Cycle Lift
set_option maxHeartbeats 12290000
set_option maxRecDepth 12296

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
variable {n : Nat}
theorem lift (v : Side) {b : Box n} {U V : List (Box n)} (t : Trade b U V) :
    Trade (add v b) (layer v U) (layer v V) := by
  obtain ⟨C,l,f⟩ := t
  refine ⟨layer v C,?_,?_⟩
  · simp only [DeltaRoots.length,l]
  rintro ⟨i,u⟩
  have w := congrArg (v.hit i * ·) (f u)
  erw [DeltaRoots.count,DeltaRoots.count,DeltaRoots.count,DeltaRoots.read]
  simpa only [Nat.mul_add,Nat.mul_left_comm _ 2] using w

theorem join (v : Nat) (b : Box n) {U V C D : List (Box (n+1))}
    (a : Trade (add (arm v 1) b) U C)
    (c : Trade (add (arm v 2) b) V D) :
    Trade (add (side v false) b) (add (side v true) b::(U++V)) (C++D) := by
  obtain ⟨W,p,q⟩ := a
  obtain ⟨Z,r,s⟩ := c
  refine ⟨W++Z,?_,?_⟩
  · simp only [List.length_append,List.length_cons]; omega
  rintro ⟨i,u⟩
  specialize q (i,u)
  specialize s (i,u)
  erw [count_join,count_join,head,count_join]
  have t := congrArg (· * hit b u) (MyrrhColor.rotation i v)
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc] at t
  erw [DeltaRoots.read] at q s
  erw [DeltaRoots.read,DeltaRoots.read]
  omega

end Ternary.MyrrhTilt
