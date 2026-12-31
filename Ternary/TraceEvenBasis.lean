import Ternary.TraceEvenAnchor

/-! Explicit reconstruction and uniqueness with one forced zero. -/
namespace Ternary.TraceEven
open Cycle Lift
set_option maxHeartbeats 10330000
set_option maxRecDepth 10336

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
open TraceDefect (value All)
open TraceBreak (opposite)
open TraceLabel (Allowed)
theorem basis (d : Thin w) (h : All L) (p : Even F) (s : Inside w F) (m : Anchor w r) :
    Allowed w (color w F r) ∧ color w F r r=false ∧ value w (color w F r) L=F ∧
    ∀ u, u r=false → value w u L=F → u=color w F r := by
  have e := recover d h p s m
  refine ⟨TraceLabel.only h (by rw [e]; exact s),TraceFace.root _ _ _,e,?_⟩
  intro u v q
  exact TraceCut.agree d h (q.trans e.symm) (v.trans (TraceFace.root _ _ _).symm)

theorem read (d : Thin w) (h : All L) (m : Anchor w r)
    (a : Allowed w u) (v : u r=false) :
    color w (value w u L) r=u := by
  have z := basis d h (TraceDefect.even _ _ _) (TraceLabel.sufficient h a) m
  exact (z.2.2.2 u v rfl).symm

end Ternary.TraceEven
