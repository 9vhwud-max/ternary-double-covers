import Ternary.BraidFlowBand

/-! A single trace controls every motion at the enlarged stage. -/
namespace Ternary.BraidFlow
open Cycle Lift
set_option maxHeartbeats 9790000
set_option maxRecDepth 9796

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
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
theorem flow (p : Ready k F N j S T) (s : Cert k F N h T) :
    ∀ a b, goes (more X Y) a b → ∃ d u v,
      Rise (connect k F j S T) a b d u v ∧ (d=0 ↔ a=b) ∧ Trace T k F (j+1) d u v := by
  rintro ⟨x,l⟩ ⟨z,r⟩ m
  rcases BraidSupply.classify m with ⟨e,rfl⟩|⟨e,q,n⟩
  · obtain ⟨d,a,b,i,z',v⟩ := p.trace _ _ e
    refine ⟨_,_,_,BraidSupply.stay i m k F j T,?_,BraidSplit.widen v⟩
    exact ⟨fun h => Prod.ext (z'.mp h) rfl,fun h => z'.mpr (Prod.mk.inj h).1⟩
  obtain ⟨t,u,i⟩ := BraidPlan.pending p s e
  obtain ⟨d,a,b,l',_⟩ := s.counted _ _ q
  refine ⟨_,_,_,BraidSupply.enter i l' m k F j,?_,add s l' u n j⟩
  exact ⟨fun h => False.elim (positive s l' u n h),
    fun h => False.elim (n (Prod.mk.inj h).2.symm)⟩

end Ternary.BraidFlow
