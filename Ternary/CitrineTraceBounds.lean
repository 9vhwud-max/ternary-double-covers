import Ternary.CitrineRoomLevel

/-! Product bounds without a common radix. -/
namespace Ternary.CitrineTrace
open Cycle Lift
set_option maxHeartbeats 12570000
set_option maxRecDepth 12576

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
theorem strictMul (q : 0<k) (h : t<F) : k*t<k*F :=
  Nat.mul_lt_mul_of_pos_left h q

theorem first (m : t<F) (n : u<G) : t+F*u<F*G := by
  have p := Nat.mul_le_mul_left F (show u+1≤G from n)
  rw [Nat.mul_succ] at p
  omega

theorem tall (s : Rule G A (k+1) T) (q : 0<k) (p : Track T k F j d a b) :
    d<F*G ∧ a<k*F+k*A := by
  obtain ⟨l,r,u,v,w,t,h,m,rfl,rfl,_⟩ := p
  have e := limit s h
  exact ⟨first m e.signal,Nat.add_lt_add (strictMul q m) (strictMul q e.height)⟩

end Ternary.CitrineTrace
