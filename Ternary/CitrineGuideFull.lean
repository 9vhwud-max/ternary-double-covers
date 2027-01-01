import Ternary.CitrineGuideGuide

/-! Reading a shared slot and finishing a level. -/
namespace Ternary.CitrineGuide
open Cycle Lift
set_option maxHeartbeats 12580000
set_option maxRecDepth 12586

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
theorem done (p : Guide k F k S T) (s : Rule G A (k+1) T) (q : 0<k) :
    Rule (F*G) (k*F+k*A) 1 S where
  found := by
    intro x y m
    obtain ⟨d,a,b,h,e,t⟩ := p.found x y m
    exact ⟨d,a,b,h,CitrineTrace.complete s q t e⟩
  sync := fun _ _ _ _ _ _ _ _ _ h e => CitrineRoom.sync s.sync (trace p h) (trace p e)
  read := p.read

theorem via (p : Guide k F j S T) (h : Via X x z) (e : Via X y z)
    (eq : S.f x=S.f y) : x=y := by
  obtain ⟨g,a,b⟩ := h
  obtain ⟨v,c,d⟩ := e
  exact p.aligned _ _ 0 g v a c _ b d eq

end Ternary.CitrineGuide
