import Ternary.TraceJoinRead

/-! Every all-pair test sees enough distinct physical contacts. -/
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
theorem count (d : Thin w) (h : All L) (a : Represents w x Y) :
    (sealedList w L).length≤Y.length+correction w L := by
  obtain ⟨B,b,t,_,s⟩ := TraceResidual.tree d h (connected d h a)
  have v := (TraceReach.nodup t).length_le_of_subset (l₂:=Y) fun {y} m => b y m
  omega

theorem allHits (x : Pt n) (q : ∀ z, Hit x z → Twice w z → z∈Y) :
    Represents w x Y :=
  fun i j v z p b c => ⟨z,q z p ⟨i,j,v,b,c⟩,b,c⟩

end Ternary.TraceJoin
