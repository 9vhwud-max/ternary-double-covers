import Ternary.TraceRootedSize

/-! Picking one representative of each component except that of the root. -/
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
def Sparse (w : ι → Pt n) (Y : List (Pt n)) (r : ι) (C : List ι) :=
  (∀ i∈C, ¬Reach w Y i r) ∧ C.Pairwise (fun i j => ¬Reach w Y i j)

def Accounts (w : ι → Pt n) (Y : List (Pt n)) (r : ι) (C : List ι) (i : ι) :=
  Reach w Y i r ∨ ∃ j∈C, Reach w Y i j

theorem select (w : ι → Pt n) (Y : List (Pt n)) (r : ι) (L : List ι) :
    ∃ C, Sparse w Y r C ∧ ∀ i∈L, Accounts w Y r C i := by
  induction L with
  | nil => exact ⟨[],⟨by simp,List.Pairwise.nil⟩,by simp⟩
  | cons i L ih =>
    obtain ⟨C,⟨e,a⟩,h⟩ := ih
    by_cases q : Accounts w Y r C i
    · refine ⟨C,⟨e,a⟩,?_⟩
      intro j m
      rcases List.mem_cons.mp m with b|b
      · subst j; exact q
      exact h j b
    refine ⟨i::C,⟨?_,List.pairwise_cons.mpr ⟨?_,a⟩⟩,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with b|b
      · subst j; exact fun t => q (Or.inl t)
      exact e j b
    · exact fun j m t => q (Or.inr ⟨j,m,t⟩)
    intro j m
    rcases List.mem_cons.mp m with b|b
    · subst j; exact Or.inr ⟨i,by simp,.loop i⟩
    rcases h j b with t|⟨k,v,z⟩
    · exact Or.inl t
    exact Or.inr ⟨k,List.mem_cons_of_mem _ v,z⟩

end Ternary.TraceClass
