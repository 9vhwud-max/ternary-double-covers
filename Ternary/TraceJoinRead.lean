import Ternary.TraceResidualTree

/-! A representative point on each tested contact suffices. -/
namespace Ternary.TraceJoin
open Cycle Lift
set_option maxHeartbeats 10690000
set_option maxRecDepth 10696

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
open TraceJoint (Joins)
open TraceGrowth (Spanning)
open TraceCount (sealedList correction)
def Represents (w : ι → Pt n) (x : Pt n) (Y : List (Pt n)) :=
  ∀ i j, i≠j → ∀ z, Hit x z → Hit (w i) z → Hit (w j) z →
    ∃ y∈Y, Hit (w i) y ∧ Hit (w j) y

theorem connected (d : Thin w) (h : All L) (a : Represents w x Y) : Joins w Y := by
  rw [TraceJoint.full d h]
  intro f p q y
  have s := TraceSpan.reads w f p (fun t v => q t (List.mem_append.mpr (Or.inl v)))
  cases e : f y with
  | false => rfl
  | true =>
    obtain ⟨z,b,c⟩ := TraceMeet.intersect p (TraceSplit.even x) e
      (TraceSplit.present (TraceCross.left x x x))
    have k : Hit x z := by
      apply Classical.byContradiction
      intro r
      rw [TraceSplit.vacant r] at c
      contradiction
    obtain ⟨i,j,m,u,v⟩ := s z b
    obtain ⟨t,l,g,r⟩ := a i j m z k u v
    have fz := TracePath.constant d p s m u v g r
    rw [fz,q t (List.mem_append.mpr (Or.inr l))] at b
    contradiction

end Ternary.TraceJoin
