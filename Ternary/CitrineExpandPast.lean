import Ternary.CitrineExpandRegion

/-! Separation of consecutive address intervals. -/
namespace Ternary.CitrineExpand
open Cycle Lift
set_option maxHeartbeats 12600000
set_option maxRecDepth 12606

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
open CitrineRoom (Window Track)
open CitrineGuide (Guide)
theorem previous (s : Rule G A (k+1) T) (p : Track T k F j d a b)
    (q : Rise T l r u v w) (e : r≠l) (m : t<F) (eq : d=t+F*u) : b<j*v := by
  obtain ⟨l',r',u',v',w',t',q',m',n,_,e'⟩ := p
  obtain ⟨_,rfl⟩ := BraidSplit.split m' m (n.symm.trans eq)
  have h := (changes s q e).1
  have g := e'.resolve_left (fun a => by have := a.1; omega)
  rw [←s.sync _ _ _ _ _ _ _ _ _ q' q]
  exact g.2

theorem positive (s : Rule G A (k+1) T) (q : Rise T l r u v w)
    (e : r≠l) (m : t<F) : t+F*u≠0 := by
  have h := Nat.mul_le_mul_left F (show 1≤u from (changes s q e).1)
  rw [Nat.mul_one] at h
  omega

end Ternary.CitrineExpand
