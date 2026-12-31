import Ternary.BraidCountSync

/-! Small first increments carry neither a child change nor an index change. -/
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
theorem short (s : Cert k F N h T) (p : Trace T k F j d a b)
    (m : d<F) : a=d ∧ b=0 := by
  obtain ⟨x,y,u,v,r,t,e,l,n,g,q⟩ := p
  have z := BraidSplit.small l (n ▸ m)
  have j := (zero s e).mp z
  rw [z,Nat.mul_zero,Nat.add_zero] at n
  rw [j,Nat.mul_zero,Nat.add_zero] at g
  exact ⟨g.trans n.symm,by simpa [Band,j] using q⟩

theorem strict (s : Cert k F N h T) (p : Trace T k F j d a b)
    (e : Rise T l r u v w) (m : t<F) (n : d=t+F*u)
    (z : r≠l) : b<j*v := by
  obtain ⟨x,y,u',v',r',t',e',m',n',_,q⟩ := p
  have a := (BraidSplit.split m' m (n'.symm.trans n)).2
  have c := BraidDeep.equal s.sync e' e a
  have vpos := (BraidCover.positive (BraidCover.bound s e) (Ne.symm z)).2.1
  rw [c] at q
  exact q.resolve_left (fun w => Nat.ne_of_gt vpos w.1)

end Ternary.BraidCount
