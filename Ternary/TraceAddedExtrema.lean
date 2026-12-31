import Ternary.TraceAddedDimension

/-! The component formula for every set of simultaneous new measurements. -/
namespace Ternary.TraceAdded
open Cycle Lift
set_option maxHeartbeats 10640000
set_option maxRecDepth 10646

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
theorem exactRank (d : Thin w) (h : All L) (i : ι) (Y : List (Pt n)) :
    ∃ r C D, Anchor w r ∧ Chart w Y r C ∧ Basis w Y D ∧
      C.length+D.length=2^n ∧
      (∀ B, Resolves w Y B → D.length≤B.length) ∧
      ∀ B, Sample w Y B → Free Even B → B.length≤D.length := by
  obtain ⟨r,m⟩ := TraceEven.select w i
  obtain ⟨C,c⟩ := TraceClass.chart h w Y r
  obtain ⟨D,s,f,t⟩ := TraceRooted.prune w Y
  exact ⟨r,C,D,m,c,⟨s,f,t⟩,finish d h m c ⟨s,f,t⟩,
    fun _ u => TraceRooted.compare s f u,fun _ u v => TraceRooted.compare u v t⟩

theorem connected (d : Thin w) (h : All L)
    (q : ∀ i, Reach w Y i r) (a : Resolves w Y D) : Total Even D := by
  have c : Chart w Y r [] :=
    ⟨⟨by simp,List.Pairwise.nil⟩,fun i => Or.inl (q i)⟩
  exact TraceChart.total d h c a

end Ternary.TraceAdded
