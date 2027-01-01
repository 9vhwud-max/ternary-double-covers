import Ternary.CitrineRoomTrack

/-! Monotone traces and uniqueness of the height. -/
namespace Ternary.CitrineRoom
open Cycle Lift
set_option maxHeartbeats 12560000
set_option maxRecDepth 12566

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
open CitrineTall (pad)
theorem widen (p : Track T k F j d a b) : Track T k F (j+1) d a b := by
  obtain ⟨l,r,u,v,w,t,q,m,h,e,z⟩ := p
  refine ⟨l,r,u,v,w,t,q,m,h,e,?_⟩
  rcases z with s|⟨s,t⟩
  · exact Or.inl s
  exact Or.inr ⟨s,Nat.lt_of_lt_of_le t (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theorem sync (s : Sync T)
    (p : Track T k F i d a b) (q : Track T k F j d a' b') : a=a' := by
  obtain ⟨x,y,u,v,r,t,e,m,n,g,_⟩ := p
  obtain ⟨x',y',u',v',r',t',e',m',n',g',_⟩ := q
  obtain ⟨l,z⟩ := BraidSplit.split m m' (n.symm.trans n')
  rw [g,g',l,BraidDeep.equal s e e' z]

end Ternary.CitrineRoom
