import Ternary.TraceChartFinish

/-! The new root sites form a relative forest. -/
namespace Ternary.TraceChart
open Cycle Lift
set_option maxHeartbeats 10630000
set_option maxRecDepth 10636

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceDefect (value)
open TraceLabel (Allowed)
open TraceBasis (site)
variable {u : ι → Bool} {Y Z : List (Pt n)}
open TraceGraph (Reach Flat)
open TracePathway (Space mark)
open TraceReach (Forest Fresh)
open TraceForest (Sample Resolves)
open TraceRooted (Basis)
open TraceClass (Sparse Chart)
theorem zero (d : Thin w) (h : All L) (a : ¬Reach w Y i r)
    (b : ¬Reach w Y j r) (e : ¬Reach w Y i j) :
    TraceMarker.bit w Y L i (site w r j)=false := by
  have k : j≠r := fun z => b (by rw [z]; exact .loop r)
  rw [TraceMarker.bit,TraceChord.double d h k (TraceBasis.own _ _ _) (TraceBasis.root _ _ _),
    TraceMarker.off e,TraceMarker.off a]
  rfl

theorem forest (d : Thin w) (h : All L) (m : Anchor w r) (s : Sparse w Y r C) :
    Forest w Y (C.map (site w r)) := by
  induction C with
  | nil => exact True.intro
  | cons i C ih =>
    have a := s.1 i (by simp)
    have b (j) (z : j∈C) := s.1 j (List.mem_cons_of_mem _ z)
    obtain ⟨e,v⟩ := List.pairwise_cons.mp s.2
    refine ⟨(TraceReach.fresh d h).mpr ?_,ih ⟨b,v⟩⟩
    have k := TraceMarker.valid d h m a
    refine ⟨_,⟨k.1,k.2.1,TraceLone.append ?_ k.2.2⟩,
      TraceMarker.separates d h (TraceBasis.own _ _ _) (TraceBasis.root _ _ _) a⟩
    intro x q
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp q
    exact zero d h a (b j t) (e j t)

end Ternary.TraceChart
