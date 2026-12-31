import Ternary.TraceClassSelect

/-! A component chart on the whole occurrence list. -/
namespace Ternary.TraceClass
open Cycle Lift
set_option maxHeartbeats 10620000
set_option maxRecDepth 10626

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
def Chart (w : ι → Pt n) (Y : List (Pt n)) (r : ι) (C : List ι) :=
  Sparse w Y r C ∧ ∀ i, Accounts w Y r C i

theorem chart (h : All L) (w : ι → Pt n) (Y : List (Pt n)) (r : ι) :
    ∃ C, Chart w Y r C := by
  obtain ⟨C,a,b⟩ := select w Y r L
  exact ⟨C,a,fun i => b i (h.has i)⟩

theorem nodup (s : Sparse w Y r C) : C.Nodup :=
  s.2.imp fun {i j} m e => m (by rw [e]; exact .loop j)

theorem determine (c : Chart w Y r C) (a : Flat w Y u)
    (b : ∀ i∈C, u i=u r) (j : ι) : u j=u r := by
  rcases c.2 j with t|⟨i,h,t⟩
  · exact a t
  exact (a t).trans (b i h)

end Ternary.TraceClass
