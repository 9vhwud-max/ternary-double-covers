import Ternary.MyrrhTraceMirror

/-! Joint reconstruction inside a single fork. -/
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
theorem agree (u : Law D T F) {p : T.live x=true} {q : T.live y=true}
    {s : T.live v=true} {t : T.live w=true} {z : (node P D.c).Key}
    (a : z∈(fork (u.ranges x p).next (u.ranges y q).next).extra)
    (b : z∈(fork (u.ranges v s).next (u.ranges w t).next).extra)
    (eq : (meter D k R j).f (false,x,y)=(meter D k R j).f (false,v,w))
    (h : Clue (meter D k R j).b (fork (u.ranges x p).next (u.ranges y q).next)
      (fork (u.ranges v s).next (u.ranges w t).next) z) : x=v ∧ y=w := by
  rcases MyrrhCrown.moves _ _ a with rfl|⟨l,m,rfl⟩|⟨r,n,rfl⟩ <;>
    rcases MyrrhCrown.moves _ _ b with e|⟨l',m',e⟩|⟨r',n',e⟩ <;> cases e
  · exact ⟨rfl,rfl⟩
  · exact ⟨MyrrhTrace.left u (u.ranges _ _) m m' eq h,rfl⟩
  · exact False.elim (MyrrhTrace.diagonal (u.ranges _ _) (u.ranges _ _)
      (u.ranges _ _) (u.ranges _ _) m n' h)
  · exact False.elim (MyrrhTrace.diagonal (u.ranges _ _) (u.ranges _ _)
      (u.ranges _ _) (u.ranges _ _) m' n (MyrrhTrace.swap h))
  · exact ⟨rfl,MyrrhTrace.right u (u.ranges _ _) n n' eq h⟩

end Ternary.MyrrhCode
