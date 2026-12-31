import Ternary.TraceReachFresh

/-! A forest is built backwards by joining different components. -/
namespace Ternary.TraceReach
open Cycle Lift
set_option maxHeartbeats 10590000
set_option maxRecDepth 10596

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
def Forest (w : ι → Pt n) (Y : List (Pt n)) : List (Pt n) → Prop
  | [] => True
  | x::B => Fresh w (B++Y) x ∧ Forest w Y B

theorem append : Forest w Y (B++D) ↔ Forest w (D++Y) B ∧ Forest w Y D := by
  induction B with
  | nil => simp [Forest]
  | cons x B ih => simp only [List.cons_append,Forest,List.append_assoc,ih,and_assoc]

theorem nodup (p : Forest w Y B) : B.Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons x B ih =>
    exact List.nodup_cons.mpr ⟨fun a => newSite p.1 (List.mem_append.mpr (Or.inl a)),ih p.2⟩

end Ternary.TraceReach
