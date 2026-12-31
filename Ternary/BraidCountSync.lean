import Ternary.BraidSplitTrace

/-! A trace computes the second increment from the first. -/
namespace Ternary.BraidCount
open Cycle Lift
set_option maxHeartbeats 9750000
set_option maxRecDepth 9756

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
theorem sync (s : Sync T) (p : Trace T k F i d a b)
    (q : Trace T k F j d a' b') : a=a' := by
  obtain ⟨x,y,u,v,r,t,e,m,n,g,_⟩ := p
  obtain ⟨x',y',u',v',r',t',e',m',n',g',_⟩ := q
  obtain ⟨l,z⟩ := BraidSplit.split m m' (n.symm.trans n')
  rw [g,g',l,BraidDeep.equal s e e' z]

theorem zero (s : Cert k F N h T) (e : Rise T l r u v w) : u=0 ↔ v=0 := by
  have g := BraidCover.bound s e
  exact g.zero.trans g.still.symm

theorem both (m : t<F) (q : F≤k) (g : u=0 ↔ v=0) :
    t+F*u=0 ↔ t+k*v=0 := by
  have e : F≠0 := by omega
  have j : k≠0 := by omega
  simp only [Nat.add_eq_zero_iff,Nat.mul_eq_zero,e,j,g]

end Ternary.BraidCount
