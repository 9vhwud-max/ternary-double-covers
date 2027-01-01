import Ternary.CitrineTraceBounds

/-! Restoring the strict address inequality when the queue is empty. -/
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
theorem exactGap (s : Rule G A (k+1) T) (p : Track T k F k d a b) :
    (d=0 ∧ a=0 ∧ b=0) ∨ (0<d ∧ b+1≤a) := by
  obtain ⟨l,r,u,v,w,t,h,m,rfl,rfl,e⟩ := p
  rcases e with ⟨rfl,bk,z⟩|⟨nu,bv⟩
  · obtain ⟨_,rfl,_⟩ := stationary s h rfl
    by_cases e : t=0
    · simp [e,z e]
    have q := Nat.mul_le_mul_left k (show 1≤t by omega)
    rw [Nat.mul_one] at q
    simp only [Nat.mul_zero,Nat.add_zero]
    omega
  have q := Nat.mul_le_mul_left F (show 1≤u from nu)
  rw [Nat.mul_one] at q
  omega

theorem complete {same : Prop} (s : Rule G A (k+1) T) (q : 0<k)
    (p : Track T k F k d a b) (e : d=0 ↔ same) :
    Limit (F*G) (k*F+k*A) 1 d a b same :=
  ⟨(tall s q p).1,(tall s q p).2,e,exactGap s p⟩

end Ternary.CitrineTrace
