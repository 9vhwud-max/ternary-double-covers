import Ternary.TraceReachJoin

/-! Restricting arbitrary actual observations to the relative nullspace. -/
namespace Ternary.TraceForest
open Cycle Lift
set_option maxHeartbeats 10600000
set_option maxRecDepth 10606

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
def Sample (w : ι → Pt n) (Y D : List (Pt n)) :=
  ∀ x∈D, ¬Twice w x ∨ x∈Y

def Resolves (w : ι → Pt n) (Y D : List (Pt n)) :=
  ∀ f, Even f → Null D f → Inside w f ∧ Null Y f

theorem back (a : Sample w Y D) (q : Space w Y F) : Null D F := by
  intro x t
  exact (a x t).elim (fun k => TraceFace.zero q.2.1 k) (q.2.2 x)

theorem front (t : Resolves w Y D) (q : Even F) (v : Null D F) : Space w Y F :=
  ⟨q,t F q v⟩

theorem eqv (a : Sample w Y D) (t : Resolves w Y D) (p : Even F) :
    Null (B++D) F ↔ Space w (B++Y) F := by
  constructor
  · intro k
    obtain ⟨s,m⟩ := t F p fun x j => k x (List.mem_append.mpr (Or.inr j))
    exact ⟨p,s,TraceLone.append (fun x j => k x (List.mem_append.mpr (Or.inl j))) m⟩
  rintro ⟨q,s,m⟩
  exact TraceLone.append (fun x j => m x (List.mem_append.mpr (Or.inl j)))
    (back a ⟨q,s,fun x j => m x (List.mem_append.mpr (Or.inr j))⟩)

end Ternary.TraceForest
