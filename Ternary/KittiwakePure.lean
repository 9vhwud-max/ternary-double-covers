import Ternary.KittiwakeLift

/-! A source cannot display a transverse star on a pure coordinate. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


open Active.Refine.Foot Active.Refine.Foot.Offset Beacon

theorem star_solo {i j : Fin d} (p : FlareCut.Balanced A)
    (h : display A M i j none) (ne : i≠j) : Solo A j := by
  obtain ⟨x,⟨e,a,_,c⟩,g⟩ := h
  have q : put x i none = x := by rw [← e,put_back]
  obtain ⟨b,m,r⟩ := Quartz.missing p (i:=i) (x:=x)
    (by rw [lineMod p] at c;omega) (by rw [q];exact a) 0
  have w : ∃ t, 0<oddHit (put x i t) b := by
    have := in_line (List.mem_filter.mp m).2 (some 1)
    refine ⟨some 1,?_⟩
    rw [this,r]
    decide
  obtain ⟨u,hb⟩ := w
  exact ⟨b,(List.mem_filter.mp m).1,mark_one hb
    ((axis_put_other x i j u ne).trans g)⟩

end Ternary.Kittiwake
