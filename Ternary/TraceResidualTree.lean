import Ternary.TraceResidualBase

/-! An exact forest selected from a connected measurement region. -/
namespace Ternary.TraceResidual
open Cycle Lift
set_option maxHeartbeats 10680000
set_option maxRecDepth 10686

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
theorem tree (d : Thin w) (h : All L) (v : Joins w Y) :
    ∃ B, (∀ x∈B, x∈Y) ∧ Forest w [] B ∧ Joins w B ∧
      B.length+correction w L=(sealedList w L).length := by
  obtain ⟨D,a,s,t⟩ := base w
  obtain ⟨B,q⟩ := TraceGrowth.choose d h [] Y
  have k : Joins w B := by
    intro i j
    simpa only [List.append_nil] using (TraceDrop.graph d h q i j).mpr
      (by rw [List.append_nil];exact v i j)
  have z := TraceRooted.freshStep d h a q.1
  rw [List.append_nil] at z
  have l := TraceSpan.tight z.2.1 (sufficient d h k z.2.2)
  rw [List.length_append] at l
  have e := TraceSpace.balance d h s a.2.1 t
  exact ⟨B,q.2.1,q.1,k,by omega⟩

theorem onBox (d : Thin w) (h : All L) (x : Pt n) :
    ∃ B, (∀ y∈B, Hit x y) ∧ Forest w [] B ∧ Joins w B ∧
      B.length+correction w L=(sealedList w L).length := by
  classical
  let Y := (TraceShell.cube n).filter fun y => decide (Hit x y)
  have e (y) : y∈Y ↔ Hit x y := by simp [Y,TraceRing.full]
  obtain ⟨B,t,f,v,k⟩ := tree d h (TraceJoint.box (Y:=Y) d h x (fun y => (e y).mpr))
  exact ⟨B,fun y m => (e y).mp (t y m),f,v,k⟩

end Ternary.TraceResidual
