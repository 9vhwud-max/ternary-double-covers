import Ternary.CitrineGuideFull

/-! A pending slot leaves every previous child fixed. -/
namespace Ternary.CitrineAdmit
open Cycle Lift
set_option maxHeartbeats 12590000
set_option maxRecDepth 12596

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
theorem localKey (s : Rule G A (k+1) T)
    (p : Track T k F j d a b) (n : d<F) : a=k*d ∧ b<k := by
  obtain ⟨x,y,u,v,w,t,h,m,rfl,rfl,e⟩ := p
  have q := BraidSplit.small m n
  have v0 := (stationary s h q).2.1
  have l := (e.resolve_right (fun r => by have := r.1; omega)).2.1
  simp [q,v0,l]

theorem pending (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (e : Via X x z) : ∃ t b, t<F ∧ b<k ∧ Rise S x z t (k*t) b := by
  obtain ⟨q,h,m⟩ := e
  have v := List.mem_of_getElem? h
  obtain ⟨d,a,b,t,_,r⟩ := p.found _ _ ((X.sound x).inside _ v z m)
  obtain ⟨i,l,w,_⟩ := p.small x q v z m
  have j := t.first
  have n : d<F := by omega
  obtain ⟨rfl,bk⟩ := localKey s r n
  exact ⟨d,b,n,bk,t⟩

end Ternary.CitrineAdmit
