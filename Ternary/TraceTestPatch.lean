import Ternary.TraceSideThird

/-! Producing a smaller pair of triangles around a true edge. -/
namespace Ternary.TraceTest
open Cycle Lift
set_option maxHeartbeats 10220000
set_option maxRecDepth 10226

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
theorem patch (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (v : Tri w i j k t) (j1 : link w F i j=true) :
    ∃ l x, Patch w i j k l t x := by
  let x := TraceCross.joint (w i) (w j) (w k)
  have b : Hit (w i) x := TraceCross.left _ _ _
  have c : Hit (w j) x := TraceCross.right _ _ _
  have m := (TracePath.read d p s u b c).symm.trans j1
  obtain ⟨l,e,q⟩ := TraceSide.third d p s u b c v.1 m
  refine ⟨l,x,b,c,v,e.trans ((TraceCross.endAt _ _ _ _).mpr v),q,?_⟩
  intro o z h
  exact z ((TraceCross.endAt _ _ _ o).mp h)

theorem top (v : Patch w i j k l t x) : w l t=x t := by
  rw [v.agrees]
  exact (TraceCross.exclude v.apart (v.left t) (v.right t)).symm

end Ternary.TraceTest
