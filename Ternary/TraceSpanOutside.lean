import Ternary.TraceSpanBounds

/-! Readings determining the exterior of a double locus. -/
namespace Ternary.TraceSpan
open Cycle Lift
set_option maxHeartbeats 10410000
set_option maxRecDepth 10416

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
def Reads (w : ι → Pt n) (B : List (Pt n)) :=
  ∀ f, Even f → Null B f → Inside w f

def Outside (w : ι → Pt n) (B : List (Pt n)) :=
  ∀ x∈B, ¬Twice w x

open Classical in
noncomputable def exterior (w : ι → Pt n) :=
  (TraceShell.cube n).filter (fun x => decide (¬Twice w x))

theorem which : x∈exterior w ↔ ¬Twice w x := by
  simp [exterior,TraceRing.full]

theorem outside (w : ι → Pt n) : Outside w (exterior w) :=
  fun _ h => which.mp h

theorem reads (w : ι → Pt n) : Reads w (exterior w) := by
  intro f _ q x e
  apply Classical.byContradiction
  intro t
  rw [q x (which.mpr t)] at e
  contradiction

theorem prune (w : ι → Pt n) :
    ∃ D, Free Even D ∧ Outside w D ∧ Reads w D := by
  obtain ⟨D,v,h,z⟩ := TraceLone.prune Even (exterior w)
  exact ⟨D,v,fun x b => outside w x (h x b),fun f p q => reads w f p (z f p q)⟩

end Ternary.TraceSpan
