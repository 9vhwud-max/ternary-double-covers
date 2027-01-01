import Ternary.CitrineBoostUnit

/-! Three readings and one changing branch. -/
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
def Window (k j t u v b : Nat) :=
  (u=0 ∧ b<k ∧ (t=0 → b=0)) ∨ (0<u ∧ b<j*v)

def Track (T : Meter Y) (k F j d a b : Nat) :=
  ∃ l r : Y.board.Key, ∃ u v w t, Rise T l r u v w ∧ t<F ∧
       d=t+F*u ∧ a=k*t+k*v ∧ Window k j t u v b

theorem base (T : Meter Y) (m : t<F) (n : b<k) (e : t=0 → b=0) :
    Track T k F 0 t (k*t) b := by
  obtain ⟨x,_⟩ := List.exists_mem_of_length_pos (GroveRule.nonempty Y.board)
  exact ⟨x,x,0,0,0,t,BraidDeep.idle _ _,m,by simp,by simp,Or.inl ⟨rfl,n,e⟩⟩

end Ternary.CitrineRoom
