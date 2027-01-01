import Ternary.CitrineAdmitPending

/-! The address interval for a changing child. -/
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
theorem region (s : Rule G A (k+1) T) (q : Rise T l r u v w)
    (e : r≠l) (h : b<k) (j : Nat) : j*v≤b+j*v+w ∧ b+j*v+w<(j+1)*v := by
  have p := (changes s q e).2
  rw [Nat.succ_mul]
  omega

theorem step (s : Rule G A (k+1) T) (q : Rise T l r u v w)
    (e : r≠l) (h : b<k) (m : t<F) (j : Nat) :
    Track T k F (j+1) (t+F*u) (k*t+k*v) (b+j*v+w) :=
  ⟨l,r,u,v,w,t,q,m,rfl,rfl,Or.inr ⟨(changes s q e).1,(region s q e h j).2⟩⟩

end Ternary.CitrineExpand
